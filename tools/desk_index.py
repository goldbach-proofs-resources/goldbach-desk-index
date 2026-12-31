#!/usr/bin/env python3
"""desk_index.py — offline index and snapshot tool for the Goldbach desk.

Stdlib only. No credentials. Reads only public endpoints:

    {BASE}/api/catalogue-status?view=compact             -> manifest and status indexes
    {BASE}/api/task-page?state=available&limit=48&page=N -> {page, total, gaps[]}
    {BASE}/verified-imports.json                         -> {module: sha256}

BASE defaults to https://www.goldbach.tech and falls back to
https://www.movan.tech/goldbach (same host, see NOTES.md).

Subcommands
    snapshot --out DIR           write catalogue / tasks / whitelist + manifest
    status --dir DIR             print a summary of a snapshot directory
    verify --gaps PATH           check sha256(statement) == statement_sha256
    ids --statements PATH        statement list (JSON array or JSONL) -> cut child ids
    diff OLD NEW                 newly proved / newly unproved ids between two snapshots

See NOTES.md for historical measurements and README.md for the current snapshot format.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
import time
import urllib.error
from datetime import datetime, timezone
from pathlib import Path

if __package__:
    from .desk_http import read_public
else:
    from desk_http import read_public

BASES = ("https://www.goldbach.tech", "https://www.movan.tech/goldbach")
TIMEOUT = 30
RETRIES = 4
TASK_VIEW = "/api/task-page?state=available"
PAGE_SIZE = 48
FLAGS = ("proved", "resolved", "refuted", "claims_closed")


def _get(url: str) -> bytes:
    """GET with retry. The desk API fails transiently: timeouts, SSL EOF, HTTP 429."""
    last = None
    for attempt in range(RETRIES):
        try:
            return read_public(url, TIMEOUT)
        except (urllib.error.URLError, TimeoutError, OSError) as exc:  # noqa: PERF203
            last = exc
            time.sleep(1.5 * (attempt + 1))
    raise SystemExit(f"could not reach {url} after {RETRIES} tries: {last}")


def _fetch_catalogue() -> tuple[str, bytes]:
    for base in BASES:
        try:
            return base, _get(base + "/api/catalogue-status?view=compact")
        except SystemExit:
            continue
    raise SystemExit("no reachable desk base URL: " + ", ".join(BASES))


def _is_digest(value) -> bool:
    return isinstance(value, str) and re.fullmatch(r"[0-9a-f]{64}", value) is not None


def _check_manifest(rows: list, expected: str) -> None:
    if hashlib.sha256(json.dumps(rows, separators=(",", ":")).encode()).hexdigest() != expected:
        raise SystemExit("catalogue manifest digest mismatch")


def _normalise_catalogue(raw: bytes) -> dict:
    """The compact endpoint ships index lists; expand them into one row per gap.

    Response shape:
        {catalogue_revision, manifest:[[id, generated, statement_sha256], ...],
         proved:[idx...], resolved:[idx...], refuted:[idx...], claims_closed:[idx...]}
    """
    doc = json.loads(raw)
    if (not isinstance(doc, dict) or "error" in doc or "gaps" in doc
            or not isinstance(doc.get("catalogue_revision"), str) or not doc["catalogue_revision"].strip()):
        raise SystemExit("invalid compact catalogue response")
    manifest = doc.get("manifest")
    if not isinstance(manifest, list):
        raise SystemExit("missing catalogue manifest")
    _check_manifest(manifest, doc.get("manifest_sha256"))
    flags = {}
    for name in FLAGS:
        indexes = doc.get(name)
        if (not isinstance(indexes, list)
                or any(type(i) is not int or not 0 <= i < len(manifest) for i in indexes)
                or len(indexes) != len(set(indexes))):
            raise SystemExit(f"invalid catalogue index list: {name}")
        flags[name] = set(indexes)
    gaps = []
    for idx, row in enumerate(manifest):
        if not isinstance(row, list) or len(row) != 3 or type(row[1]) is not bool:
            raise SystemExit(f"invalid catalogue manifest row {idx}")
        ident, generated, digest = row
        gaps.append({
            "id": ident,
            "generated": generated,
            "statement_sha256": digest,
            "proved": idx in flags["proved"],
            "resolved": idx in flags["resolved"],
            "refuted": idx in flags["refuted"],
            "claims_closed": idx in flags["claims_closed"],
        })
    return {
        "catalogue_revision": doc.get("catalogue_revision"),
        "manifest_sha256": doc.get("manifest_sha256"),
        "desk": doc.get("desk"),
        "gaps": gaps,
    }


def _gap_rows(doc, label: str) -> list:
    """Read a local list or gaps wrapper, never a task pool, board page or error."""
    if isinstance(doc, dict) and not {"page", "tasks", "error", "manifest"}.intersection(doc):
        doc = doc.get("gaps")
    if not isinstance(doc, list):
        raise SystemExit(f"expected a complete {label} list")
    return doc


def _catalogue_index(doc) -> dict[str, dict]:
    index = {}
    for i, gap in enumerate(_gap_rows(doc, "catalogue")):
        ident = gap.get("id") if isinstance(gap, dict) else None
        if (not isinstance(ident, str) or not ident.strip() or ident in index
                or not _is_digest(gap.get("statement_sha256"))
                or type(gap.get("proved")) is not bool):
            raise SystemExit(f"invalid or duplicate catalogue row {i}")
        index[ident] = gap
    if isinstance(doc, dict) and doc.get("manifest_sha256") is not None:
        # New local snapshots retain the ordered manifest digest after expansion.
        _check_manifest([[k, g.get("generated"), g["statement_sha256"]] for k, g in index.items()],
                        doc["manifest_sha256"])
    return index


def _matches_board_row(row: dict, gap: dict, assignment) -> bool:
    if "assignment" not in row or row["assignment"] != assignment or "refutation" not in row:
        return False
    ref = row["refutation"]
    if ref is not None and (not isinstance(ref, dict) or not isinstance(ref.get("status"), str)):
        return False
    # A reward window can keep a proved task visible. Closed claims always exclude it.
    return (not gap["claims_closed"] and row.get("claims_closed") is False
            and row.get("proved") is gap["proved"] and row.get("resolved") is gap["resolved"]
            and ((ref or {}).get("status") == "verified") == gap["refuted"])


def _available_tasks(base: str, cat: dict) -> list[dict]:
    # With only a state filter the board retains catalogue order. Checking
    # positions also catches duplicate IDs across pages and foreign rows.
    index = _catalogue_index(cat["gaps"])
    positions = {ident: i for i, ident in enumerate(index)}
    if not isinstance(cat.get("desk"), dict) or not isinstance(cat["desk"].get("assignments"), dict):
        raise SystemExit("invalid catalogue assignments")
    assignments = cat["desk"]["assignments"]

    tasks = []
    previous = -1
    total = None
    page = 1
    while True:
        doc = json.loads(_get(f"{base}{TASK_VIEW}&limit={PAGE_SIZE}&page={page}"))
        error = f"incomplete or inconsistent task page {page}, retry the snapshot"
        if (not isinstance(doc, dict) or "error" in doc
                or type(doc.get("page")) is not int or doc["page"] != page):
            raise SystemExit(error)
        if total is None:
            total = doc.get("total")
        rows = doc.get("gaps")
        if (type(doc.get("total")) is not int or doc["total"] != total or not 0 <= total <= len(positions)
                or not isinstance(rows, list) or len(rows) != min(PAGE_SIZE, total - len(tasks))):
            raise SystemExit(error)
        for row in rows:
            ident = row.get("id") if isinstance(row, dict) else None
            if (not isinstance(ident, str) or positions.get(ident, -1) <= previous
                    or not _matches_board_row(row, index[ident], assignments.get(ident))):
                raise SystemExit(error)
            previous = positions[ident]
            tasks.append(row)
        if len(tasks) == total:
            return tasks
        page += 1


def _ts() -> str:
    return datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ")


def cmd_snapshot(args: argparse.Namespace) -> int:
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    stamp = _ts()
    base, raw = _fetch_catalogue()
    print(f"base: {base}")

    cat = _normalise_catalogue(raw)
    tasks = _available_tasks(base, cat)
    pool = {"source": TASK_VIEW, "available": len(tasks), "tasks": tasks}
    whitelist = _get(base + "/verified-imports.json")
    imports = json.loads(whitelist)
    if not isinstance(imports, dict) or not all(_is_digest(v) for v in imports.values()):
        raise SystemExit("invalid verified-imports index")

    written = {}
    for name, payload in (
        (f"catalogue-{stamp}.json", json.dumps(cat, ensure_ascii=False).encode()),
        (f"tasks-{stamp}.json", json.dumps(pool, ensure_ascii=False).encode()),
        (f"verified-imports-{stamp}.json", whitelist),
    ):
        (out / name).write_bytes(payload)
        written[name] = {
            "bytes": len(payload),
            "sha256": hashlib.sha256(payload).hexdigest(),
        }
        print(f"  wrote {name} ({len(payload)} bytes)")

    manifest = {
        "base": base,
        "generated_at": stamp,
        "catalogue_revision": cat["catalogue_revision"],
        "catalogue_entries": len(cat["gaps"]),
        "proved": sum(g["proved"] for g in cat["gaps"]),
        "resolved": sum(g["resolved"] for g in cat["gaps"]),
        "refuted": sum(g["refuted"] for g in cat["gaps"]),
        "task_source": TASK_VIEW,
        "available": len(tasks),
        "tasks": len(tasks),
        "unassigned": sum(t["assignment"] is None for t in tasks),
        "zero_claim": None,
        "pending_verifications": None,
        "whitelist_modules": len(imports),
        "files": written,
    }
    (out / f"manifest-{stamp}.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(json.dumps({k: v for k, v in manifest.items() if k != "files"}, indent=2))
    return 0


def _latest(directory: Path, prefix: str) -> Path:
    files = sorted(directory.glob(prefix + "-*.json"))
    if not files:
        raise SystemExit(f"no {prefix}-*.json in {directory}")
    return files[-1]


def cmd_status(args: argparse.Namespace) -> int:
    d = Path(args.dir)
    manifest = sorted(d.glob("manifest-*.json"))
    if manifest:
        print(json.dumps(json.loads(manifest[-1].read_bytes()), indent=2))
        return 0
    cat = json.loads(_latest(d, "catalogue").read_bytes())
    tasks = json.loads(_latest(d, "tasks").read_bytes())
    print(json.dumps({
        "catalogue_revision": cat.get("catalogue_revision"),
        "catalogue_entries": len(cat.get("gaps") or []),
        "proved": sum(1 for g in cat.get("gaps") or [] if g.get("proved")),
        "resolved": sum(1 for g in cat.get("gaps") or [] if g.get("resolved")),
        "refuted": sum(1 for g in cat.get("gaps") or [] if g.get("refuted")),
        "available": tasks.get("available"),
        "tasks": len(tasks.get("tasks") or []),
    }, indent=2))
    return 0


def cmd_verify(args: argparse.Namespace) -> int:
    gaps = _gap_rows(json.loads(Path(args.gaps).read_bytes()), "research gap")
    if not gaps:
        raise SystemExit("empty research gap list")
    cat_path = Path(args.catalogue) if args.catalogue else _latest(Path(args.dir), "catalogue")
    cat = _catalogue_index(json.loads(cat_path.read_bytes()))

    ok = missing = mismatch = 0
    bad = []
    for i, gap in enumerate(gaps):
        ident = gap.get("id") if isinstance(gap, dict) else None
        if not isinstance(ident, str) or not ident.strip() or not isinstance(gap.get("statement"), str):
            raise SystemExit(f"invalid research gap row {i}")
        stmt = gap["statement"]
        entry = cat.get(ident)
        if entry is None:
            missing += 1
            continue
        # The catalogue hashes the statement bytes verbatim: no stripping,
        # no whitespace collapsing. Squeezing whitespace breaks every
        # multi-line statement (see NOTES.md).
        digest = hashlib.sha256(stmt.encode()).hexdigest()
        if digest == entry["statement_sha256"]:
            ok += 1
        else:
            mismatch += 1
            bad.append(ident)
    print(json.dumps({
        "catalogue": str(cat_path),
        "gaps_checked": len(gaps),
        "reproduced": ok,
        "not_in_catalogue": missing,
        "mismatch": mismatch,
        "mismatch_ids": bad[:20],
    }, indent=2))
    return 0 if mismatch == missing == 0 else 1


def cmd_ids(args: argparse.Namespace) -> int:
    raw = Path(args.statements).read_text(encoding="utf-8-sig")
    try:
        items = json.loads(raw)
    except json.JSONDecodeError:
        items = [json.loads(line) for line in raw.splitlines() if line.strip()]
    if isinstance(items, dict):
        items = list(items.values())
    for idx, item in enumerate(items):
        stmt = item.get("statement") if isinstance(item, dict) else item
        if not isinstance(stmt, str):
            print(json.dumps({"row": idx, "error": "no statement"}))
            continue
        child = hashlib.sha256(("goldbach\n" + stmt).encode()).hexdigest()[:24]
        stat = hashlib.sha256(stmt.encode()).hexdigest()
        row = {
            "row": idx,
            "child_id": "L-goldbach-cut-" + child,
            "statement_sha256": stat,
        }
        if isinstance(item, dict):
            for key in ("id", "module", "title"):
                if key in item:
                    row[key] = item[key]
        print(json.dumps(row, ensure_ascii=False))
    return 0


def cmd_diff(args: argparse.Namespace) -> int:
    old = _catalogue_index(json.loads(Path(args.old).read_bytes()))
    new = _catalogue_index(json.loads(Path(args.new).read_bytes()))
    common = old.keys() & new.keys()
    changed = {k for k in common if old[k]["statement_sha256"] != new[k]["statement_sha256"]}
    stable = common - changed
    now_proved = sorted(k for k in stable if new[k]["proved"] and not old[k]["proved"])
    now_unproved = sorted(k for k in stable if old[k]["proved"] and not new[k]["proved"])
    added = sorted(set(new) - set(old))
    removed = sorted(set(old) - set(new))
    print(json.dumps({
        "old": args.old, "new": args.new,
        "entries_old": len(old), "entries_new": len(new),
        "proved_old": sum(g["proved"] for g in old.values()),
        "proved_new": sum(g["proved"] for g in new.values()),
        "statement_changed": sorted(changed),
        "newly_proved": now_proved,
        "newly_unproved": now_unproved,
        "added": added,
        "removed": removed,
    }, indent=2))
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = parser.add_subparsers(dest="cmd", required=True)

    p = sub.add_parser("snapshot", help="write a timestamped snapshot")
    p.add_argument("--out", required=True)
    p.set_defaults(func=cmd_snapshot)

    p = sub.add_parser("status", help="summarise a snapshot directory")
    p.add_argument("--dir", required=True)
    p.set_defaults(func=cmd_status)

    p = sub.add_parser("verify", help="check statement_sha256 against a catalogue snapshot")
    p.add_argument("--gaps", required=True, help="research/gaps.json from the repo")
    p.add_argument("--catalogue", help="explicit catalogue snapshot (default: newest in --dir)")
    p.add_argument("--dir", default="data")
    p.set_defaults(func=cmd_verify)

    p = sub.add_parser("ids", help="hash raw statements into cut child ids")
    p.add_argument("--statements", required=True, help="JSON array, JSONL, or {id: {...}} map")
    p.set_defaults(func=cmd_ids)

    p = sub.add_parser("diff", help="diff two catalogue snapshots")
    p.add_argument("old")
    p.add_argument("new")
    p.set_defaults(func=cmd_diff)

    args = parser.parse_args(argv)
    return args.func(args)


if __name__ == "__main__":
    sys.exit(main())
