"""Offline regressions for public board snapshots. Run unittest discover -s tools."""

import gzip
import hashlib
import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest.mock import patch
from urllib.parse import parse_qs, urlsplit

import audit_batch
import closure
import desk_index


def digest(value):
    return hashlib.sha256(value).hexdigest()


def catalogue(ids):
    rows = [[ident, False, digest(ident.encode())] for ident in ids]
    token = digest(json.dumps(rows, separators=(",", ":")).encode())
    return dict(catalogue_revision="test", manifest=rows, manifest_sha256=token,
                desk={"assignments": {}}, proved=[], resolved=[], claims_closed=[], refuted=[])


class PublicReaderTests(unittest.TestCase):
    def test_truncated_gzip_is_retried_without_passing_partial_json_to_the_caller(self):
        payload = gzip.compress(b'{"total":0,"gaps":[]}')
        truncated = io.BytesIO(payload[:-2])
        valid = io.BytesIO(payload)
        truncated.headers = valid.headers = {"Content-Encoding": "gzip"}
        with patch("urllib.request.urlopen", side_effect=[truncated, valid]) as fetch, patch("time.sleep"):
            self.assertEqual(desk_index._get("https://example.invalid/test"), gzip.decompress(payload))
            self.assertEqual(fetch.call_count, 2)

    def test_request_compression_and_read_gzip_or_identity(self):
        body = json.dumps({"statement": "test"}).encode()
        for compressed in (True, False):
            with self.subTest(compressed=compressed), tempfile.TemporaryDirectory() as cache:
                def respond(request, timeout):
                    self.assertEqual(request.get_header("Accept-encoding"), "gzip")
                    response = io.BytesIO(gzip.compress(body) if compressed else body)
                    response.headers = {"Content-Encoding": "gzip"} if compressed else {}
                    return response

                with patch("urllib.request.urlopen", side_effect=respond) as fetch, (
                    patch.dict(audit_batch._FROZEN, clear=True)
                ), patch("time.sleep"):
                    self.assertEqual(desk_index._get("https://example.invalid/test"), body)
                    self.assertEqual(closure._fetch("L-test", cache), {"statement": "test"})
                    self.assertEqual(audit_batch.frozen("L-test"), "test")
                    self.assertEqual(fetch.call_count, 3)


class SnapshotTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.rows = [dict(id=f"L-test-{n}", assignment=None, points=n, proved=False,
                          resolved=False, claims_closed=False, refutation=None) for n in range(49)]
        self.cat = catalogue([r["id"] for r in self.rows] + ["L-test-closed"])
        self.cat.update(proved=[49], resolved=[49])
        self.imports = {"Public.Example": "a" * 64}
        self.pages = []
        self.last = {}

    def get(self, url):
        request = urlsplit(url)
        if request.path == "/api/catalogue-status":
            self.assertEqual(parse_qs(request.query), {"view": ["compact"]})
            data = self.cat
        elif request.path == "/api/task-page":
            q = parse_qs(request.query)
            page = len(self.pages) + 1
            self.assertLessEqual(page, 2)
            self.assertEqual(q, dict(state=["available"], page=[str(page)], limit=["48"]))
            self.pages.append(page)
            data = dict(page=page, total=len(self.rows), gaps=self.rows[(page-1)*48:page*48])
            if page == 2:
                data.update(self.last)
        elif request.path == "/verified-imports.json":
            data = self.imports
        else:
            self.fail(f"unexpected request {url} (legacy /api/tasks returns 410)")
        return json.dumps(data).encode()

    def snapshot(self):
        with patch.object(desk_index, "_get", self.get), redirect_stdout(io.StringIO()):
            self.assertEqual(desk_index.main(["snapshot", "--out", str(self.root)]), 0)

    def read(self, name):
        return json.loads(next(self.root.glob(name + "-*.json")).read_bytes())

    def reject_snapshot(self, message):
        self.pages.clear()
        with tempfile.TemporaryDirectory() as tmp, patch.object(self, "root", Path(tmp)):
            with self.assertRaisesRegex(SystemExit, message):
                self.snapshot()
            self.assertEqual(list(self.root.iterdir()), [])

    def test_available_is_a_view_of_the_full_catalogue(self):
        self.rows[0].update(assignment="working", parallel=True)
        self.rows[1].update(assignment="checking", reward_pool={"closes_at": 4102444800},
                            proved=True, resolved=True)
        self.cat.update(proved=[1, 49], resolved=[1, 49])
        self.rows[2].update(challenge_only=True, reported_users=3)
        self.cat["desk"]["assignments"] = {"L-test-0": "working", "L-test-1": "checking"}
        self.snapshot()
        self.assertEqual(self.pages, [1, 2])
        pool, manifest = self.read("tasks"), self.read("manifest")
        self.assertEqual(pool["tasks"], self.rows)
        self.assertEqual(pool["available"], 49)
        self.assertEqual(manifest["catalogue_entries"], 50)
        self.assertTrue(self.read("catalogue")["gaps"][-1]["proved"])
        self.assertEqual(manifest["tasks"], 49)
        self.assertEqual(manifest["task_source"], "/api/task-page?state=available")
        self.assertEqual(pool["source"], manifest["task_source"])
        self.assertEqual(manifest["unassigned"], 47)
        self.assertIsNone(manifest["zero_claim"])
        self.assertIsNone(manifest["pending_verifications"])
        for name, meta in manifest["files"].items():
            raw = (self.root / name).read_bytes()
            self.assertEqual(meta, {"bytes": len(raw), "sha256": digest(raw)})
        cat = self.read("catalogue")
        self.assertEqual(len(desk_index._catalogue_index(cat)), 50)
        cat["gaps"].pop()
        with self.assertRaisesRegex(SystemExit, "manifest digest"):
            desk_index._catalogue_index(cat)

    def test_empty_pool_does_not_erase_catalogue(self):
        self.rows = []
        self.snapshot()
        self.assertEqual(self.pages, [1])
        self.assertEqual(self.read("tasks")["tasks"], [])
        self.assertEqual(self.read("manifest")["catalogue_entries"], 50)
        self.assertIsNone(self.read("manifest")["zero_claim"])
        with self.assertRaisesRegex(SystemExit, "active_claims"):
            closure.main(["--pool", str(next(self.root.glob("tasks-*.json"))),
                          "--cache", str(self.root / "cache"), "--out", str(self.root / "out.json")])
        self.assertFalse((self.root / "cache").exists())

    def test_exact_page_does_not_request_a_clamped_page(self):
        self.rows.pop()
        self.snapshot()
        self.assertEqual(self.pages, [1])
        self.assertEqual(self.read("tasks")["available"], 48)

    def test_invalid_or_shifted_page_never_publishes(self):
        for last in ({"error": "retired"}, {"page": 1}, {"total": 48}, {"total": 50}, {"gaps": []},
                     {"gaps": self.rows[:1]}, {"gaps": [{"id": "L-unseen"}]},
                     {"gaps": [{"id": "L-test-48", "assignment": None}]},
                     {"gaps": [dict(self.rows[-1], assignment="working")]},
                     {"gaps": [dict(self.rows[-1], proved=True)]},
                     {"gaps": [{}]}, {"gaps": None}, {"gaps": self.rows[-2:]}):
            with self.subTest(last=last):
                self.last = last
                self.reject_snapshot("task page")

    def test_closed_task_is_never_available(self):
        self.rows[0]["claims_closed"] = True
        self.cat["claims_closed"] = [0]
        self.reject_snapshot("task page")

    def test_incomplete_inputs_never_publish_an_empty_catalogue(self):
        self.rows.clear()
        for change in ({"manifest": None}, {"manifest_sha256": "0" * 64}, {"desk": None},
                       {"gaps": []}, {"error": "retired"}, {"catalogue_revision": " "},
                       {"proved": [50]}, {"resolved": None}, {"refuted": [True]}):
            with self.subTest(change=change), patch.dict(self.cat, change):
                self.reject_snapshot("catalogue")

    def test_whitelist_is_checked_before_writing_files(self):
        self.imports = {"error": "not an import index"}
        self.reject_snapshot("verified-imports")

    def test_history_only_compares_same_statements_present_in_both_catalogues(self):
        old, new = self.root / "old.json", self.root / "new.json"

        def row(ident, proved, text="same"):
            return dict(id=ident, statement_sha256=digest(text.encode()), proved=proved)

        gone = [f"gone-{i:02}" for i in range(51)]
        added = [f"new-{i:02}" for i in range(51)]
        old.write_text(json.dumps([row(i, True) for i in gone] + [
            row("same-id", True), row("a", False), row("b", True)]))
        new.write_text(json.dumps({"gaps": [row(i, True) for i in added] + [
            row("same-id", False, "new"), row("a", True), row("b", False)]}))
        with redirect_stdout(io.StringIO()) as out:
            self.assertEqual(desk_index.main(["diff", str(old), str(new)]), 0)
        result = json.loads(out.getvalue())
        self.assertEqual(result["added"], added)
        self.assertEqual(result["removed"], gone)
        self.assertEqual(result["statement_changed"], ["same-id"])
        self.assertEqual(result["newly_proved"], ["a"])
        self.assertEqual(result["newly_unproved"], ["b"])

    def test_pool_or_partial_data_cannot_stand_in_for_a_catalogue(self):
        path = self.root / "test.json"
        row = dict(id="a", statement_sha256="b" * 64)
        for bad in ({"tasks": [], "available": 0}, {"total": 0, "page": 1, "gaps": []},
                    {"error": "retired", "gaps": []},
                    [row], [dict(row, proved="false")], [dict(row, proved=True)] * 2):
            with self.subTest(bad=bad), self.assertRaisesRegex(SystemExit, "catalogue"):
                path.write_text(json.dumps(bad))
                desk_index.main(["diff", str(path), str(path)])

    def test_verify_needs_full_coverage_of_requested_statements(self):
        path, gaps = self.root / "catalogue.json", self.root / "gaps.json"
        args = ["verify", "--gaps", str(gaps), "--catalogue", str(path)]
        statement = "by\n  exact True"
        gaps.write_text(json.dumps([dict(id="a", statement=statement)]))
        path.write_text(json.dumps({"available": 0, "tasks": []}))
        with self.assertRaisesRegex(SystemExit, "catalogue"):
            desk_index.main(args)
        with redirect_stdout(io.StringIO()):
            path.write_text('{"gaps":[]}')
            self.assertEqual(desk_index.main(args), 1)
            row = dict(id="a", statement_sha256=digest(statement.encode()), proved=False)
            path.write_text(json.dumps({"gaps": [row]}))
            self.assertEqual(desk_index.main(args), 0)
            for bad in ([], {"total": 0, "page": 1, "gaps": []}, {"error": "gone", "gaps": []},
                        [None], [{"id": "", "statement": "True"}], [{"id": "a", "statement": 1}]):
                with self.subTest(bad=bad), self.assertRaisesRegex(SystemExit, "research gap"):
                    gaps.write_text(json.dumps(bad))
                    desk_index.main(args)

    def test_utf8_history_and_statement_input(self):
        task = dict(id="a", plain_statement={"zh": "题"})
        (self.root / "tasks-a.json").write_bytes(json.dumps(
            dict(available=1, tasks=[task]), ensure_ascii=False).encode())
        (self.root / "catalogue-a.json").write_bytes(b'{"gaps":[]}')
        with redirect_stdout(io.StringIO()) as out:
            self.assertEqual(desk_index.main(["status", "--dir", str(self.root)]), 0)
        self.assertEqual(json.loads(out.getvalue())["available"], 1)
        path = self.root / "statements.json"
        path.write_bytes('["x ≤ y"]'.encode("utf-8-sig"))
        with redirect_stdout(io.StringIO()) as out:
            self.assertEqual(desk_index.main(["ids", "--statements", str(path)]), 0)
        self.assertEqual(json.loads(out.getvalue())["statement_sha256"], digest("x ≤ y".encode()))

    def test_closure_requires_explicit_counts_before_fetching_any_task(self):
        pool = self.root / "pool.json"
        args = ["--pool", str(pool), "--cache", str(self.root / "cache"),
                "--out", str(self.root / "closure.json")]
        with patch.object(closure, "_fetch", return_value=None) as fetch, redirect_stdout(io.StringIO()):
            for row in (self.rows[0], {"active_claims": False}, {"active_claims": None}):
                pool.write_text(json.dumps({"tasks": [dict(id="L-test-a", active_claims=0), row]}))
                with self.assertRaisesRegex(SystemExit, "active_claims"):
                    closure.main(args)
                fetch.assert_not_called()
            pool.write_text(json.dumps({"tasks": [dict(id="L-test-a", active_claims=0),
                                                  dict(id="L-test-b", active_claims=2)]}))
            self.assertEqual(closure.main(args), 0)
            self.assertEqual([c.args[0] for c in fetch.call_args_list], ["L-test-a"])


if __name__ == "__main__":
    unittest.main()
