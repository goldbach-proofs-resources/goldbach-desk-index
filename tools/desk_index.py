#!/usr/bin/env python3
"""desk_index.py — offline index and snapshot tool for the Goldbach desk.

Stdlib only. No credentials. Reads only public endpoints:

    {BASE}/api/catalogue-status?view=compact   -> {catalogue_revision, desk, gaps[]}
    {BASE}/api/tasks?limit=100&offset=N        -> {available, tasks[]}
    {BASE}/verified-imports.json               -> {module: sha256}

BASE defaults to https://www.goldbach.tech and falls back to
https://www.movan.tech/goldbach (same host, see NOTES.md).

Subcommands
    snapshot --out DIR           write catalogue / tasks / whitelist + manifest
    status --dir DIR             print a summary of a snapshot directory
    verify --gaps PATH           check sha256(statement) == statement_sha256
    ids --statements PATH        statement list (JSON array or JSONL) -> cut child ids
    diff OLD NEW                 newly proved / newly unproved ids between two snapshots

Everything here has been exercised against the live desk; see NOTES.md for the
exact numbers and for the pitfalls that make this harder than it looks.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
import time
import urllib.error
import urllib.request
from datetime import datetime, timezone
from pathlib import Path

BASES = ("https://www.goldbach.tech", "https://www.movan.tech/goldbach")
TIMEOUT = 30
RETRIES = 4


def _get(url: str) -> bytes:
    """GET with retry. The desk API fails transiently: timeouts, SSL EOF, HTTP 429."""
    last = None
    for attempt in range(RETRIES):
        try:
            req = urllib.request.Request(url, headers={"Accept": "application/json"})
            with urllib.request.urlopen(req, timeout=TIMEOUT) as resp:
                return resp.read()
        except (urllib.error.URLError, TimeoutError, OSError) as exc:  # noqa: PERF203
            last = exc
            time.sleep(1.5 * (attempt + 1))
    raise SystemExit(f"could not reach {url} after {RETRIES} tries: {last}")


def _base() -> str:
    for base in BASES:
        try:
            _get(base + "/api/catalogue-status?view=compact")
            return base
        except SystemExit:
            continue
    raise SystemExit("no reachable desk base URL: " + ", ".join(BASES))


def _normalise_catalogue(raw: bytes) -> bytes:
    """The compact endpoint ships index lists; expand them into one row per gap.

    Response shape:
        {catalogue_revision, manifest:[[id, generated, statement_sha256], ...],
         proved:[idx...], resolved:[idx...], refuted:[idx...], claims_closed:[idx...]}
    """
    doc = json.loads(raw)
    if "gaps" in doc:                      # already expanded
        return json.dumps(doc, ensure_ascii=False).encode()
    manifest = doc.get("manifest") or []
    flags = {name: set(doc.get(name) or [])
             for name in ("proved", "resolved", "refuted", "claims_closed")}
    gaps = []
    for idx, row in enumerate(manifest):
        ident, generated, digest = row[0], row[1], row[2]
        gaps.append({
            "id": ident,
            "generated": generated,
            "statement_sha256": digest,
            "proved": idx in flags["proved"],
            "resolved": idx in flags["resolved"],
            "refuted": idx in flags["refuted"],
            "claims_closed": idx in flags["claims_closed"],
        })
    return json.dumps({
        "catalogue_revision": doc.get("catalogue_revision"),
        "manifest_sha256": doc.get("manifest_sha256"),
        "desk": doc.get("desk"),
        "gaps": gaps,
    }, ensure_ascii=False).encode()


def _ts() -> str:
    return datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ")


def cmd_snapshot(args: argparse.Namespace) -> int:
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    stamp = _ts()
    base = _base()
    print(f"base: {base}")

    catalogue = _normalise_catalogue(_get(base + "/api/catalogue-status?view=compact"))
    tasks: list[dict] = []
    available = None
    offset = 0
    while True:
        chunk = json.loads(_get(f"{base}/api/tasks?limit=100&offset={offset}"))
        available = chunk.get("available", available)
        page = chunk.get("tasks") or []
        tasks.extend(page)
        offset = len(tasks)
        if not page or len(tasks) >= (available or 0):
            break
    whitelist = _get(base + "/verified-imports.json")

    written = {}
    for name, payload in (
        (f"catalogue-{stamp}.json", catalogue),
        (f"tasks-{stamp}.json", json.dumps({"available": available, "tasks": tasks},
                                           ensure_ascii=False).encode()),
        (f"verified-imports-{stamp}.json", whitelist),
    ):
        (out / name).write_bytes(payload)
        written[name] = {
            "bytes": len(payload),
            "sha256": hashlib.sha256(payload).hexdigest(),
        }
        print(f"  wrote {name} ({len(payload)} bytes)")

    cat = json.loads(catalogue)
    manifest = {
        "base": base,
        "generated_at": stamp,
        "catalogue_revision": cat.get("catalogue_revision"),
        "catalogue_entries": len(cat.get("gaps") or []),
        "proved": sum(1 for g in cat.get("gaps") or [] if g.get("proved")),
        "resolved": sum(1 for g in cat.get("gaps") or [] if g.get("resolved")),
        "refuted": sum(1 for g in cat.get("gaps") or [] if g.get("refuted")),
        "available": available,
        "tasks": len(tasks),
        "zero_claim": sum(1 for t in tasks if not t.get("active_claims")),
        "pending_verifications": sum(1 for t in tasks if t.get("pending_verifications")),
        "whitelist_modules": len(json.loads(whitelist)),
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
        print(json.dumps(json.loads(manifest[-1].read_text()), indent=2))
        return 0
    cat = json.loads(_latest(d, "catalogue").read_text())
    tasks = json.loads(_latest(d, "tasks").read_text())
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
    gaps_doc = json.loads(Path(args.gaps).read_text())
    gaps = gaps_doc.get("gaps", gaps_doc if isinstance(gaps_doc, list) else [])
    cat_path = Path(args.catalogue) if args.catalogue else _latest(Path(args.dir), "catalogue")
    cat = {g["id"]: g for g in json.loads(cat_path.read_text()).get("gaps") or []}

    ok = missing = mismatch = 0
    bad = []
    for gap in gaps:
        ident, stmt = gap.get("id"), gap.get("statement")
        entry = cat.get(ident)
        if entry is None or stmt is None:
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
    return 0 if mismatch == 0 else 1


def cmd_ids(args: argparse.Namespace) -> int:
    raw = Path(args.statements).read_text()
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
    def load(path: str) -> dict[str, bool]:
        doc = json.loads(Path(path).read_text())
        gaps = doc.get("gaps", doc if isinstance(doc, list) else [])
        return {g["id"]: bool(g.get("proved")) for g in gaps}

    old, new = load(args.old), load(args.new)
    now_proved = sorted(k for k, v in new.items() if v and not old.get(k))
    now_unproved = sorted(k for k, v in old.items() if v and not new.get(k))
    added = sorted(set(new) - set(old))
    removed = sorted(set(old) - set(new))
    print(json.dumps({
        "old": args.old, "new": args.new,
        "entries_old": len(old), "entries_new": len(new),
        "proved_old": sum(old.values()), "proved_new": sum(new.values()),
        "newly_proved": now_proved,
        "newly_unproved": now_unproved,
        "added": added[:50],
        "removed": removed[:50],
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
