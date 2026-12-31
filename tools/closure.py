#!/usr/bin/env python3
"""closure.py — walk the cut tree from the claimable pool and report parents that
are one proof away from closing.

The desk resolves a parent as soon as every premise of its cut is proved, so a
parent with exactly one unproved premise is the cheapest structural win on the
board: one submission both scores that premise and closes the ancestor. This
tool finds those parents, and the transitive worth of the chain above them.

It needs the per-gap endpoint, which is rate limited (HTTP 429), so it fetches
politely, caches every response on disk, and never refetches:

    python3 tools/closure.py --pool data/tasks-*.json --out data/closure.json

Endpoint used: {BASE}/api/task?lemma=<id>. Public, no credentials.
"""

from __future__ import annotations

import argparse
import json
import os
import time
import urllib.error
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone

if __package__:
    from .desk_http import read_public
else:
    from desk_http import read_public

BASE = "https://www.goldbach.tech"
CACHE = ".closure-cache"


def _fetch(lemma_id: str, cache_dir: str, tries: int = 4, backoff: float = 4.0):
    path = os.path.join(cache_dir, lemma_id + ".json")
    if os.path.exists(path):
        try:
            return json.load(open(path))
        except Exception:
            pass
    url = f"{BASE}/api/task?lemma={lemma_id}"
    for attempt in range(tries):
        try:
            doc = json.loads(read_public(url, 25))
            with open(path, "w") as fh:
                json.dump(doc, fh)
            return doc
        except urllib.error.HTTPError as exc:
            if exc.code == 404:
                doc = {"id": lemma_id, "missing": True}
                with open(path, "w") as fh:
                    json.dump(doc, fh)
                return doc
            time.sleep(backoff * (attempt + 1))       # 429: be patient, not clever
        except Exception:
            time.sleep(backoff * (attempt + 1))
    return None


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--pool", required=True, help="tasks-*.json snapshot")
    ap.add_argument("--out", default="data/closure.json")
    ap.add_argument("--cache", default=CACHE)
    ap.add_argument("--workers", type=int, default=2)
    ap.add_argument("--limit", type=int, default=0, help="only the N highest-point tasks")
    args = ap.parse_args(argv)

    with open(args.pool, encoding="utf-8") as fh:
        pool = json.load(fh)
    tasks = pool["tasks"]
    if pool.get("source") == "/api/task-page?state=available" or any(
            not isinstance(t, dict) or type(t.get("active_claims")) is not int
            or t["active_claims"] < 0 for t in tasks):
        raise SystemExit("closure needs explicit active_claims counts, unavailable on public board pages")
    os.makedirs(args.cache, exist_ok=True)
    zero = [t for t in tasks if t["active_claims"] == 0]
    zero.sort(key=lambda t: -(t.get("points") or 0))
    if args.limit:
        zero = zero[: args.limit]
    print(f"{len(tasks)} claimable, walking {len(zero)} zero-claim tasks", flush=True)

    def one(t):
        doc = _fetch(t["id"], args.cache)
        if not doc or doc.get("missing"):
            return None
        return {
            "id": t["id"],
            "points": doc.get("points"),
            "parent": doc.get("route_parent"),
            "depth": doc.get("depth"),
            "track": doc.get("track"),
            "children": list((doc.get("cut_inputs") or {}).keys()),
        }

    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        deltas = [r for r in pool.map(one, zero) if r]
    print(f"resolved {len(deltas)} children", flush=True)

    parent_ids = sorted({d["parent"] for d in deltas if d["parent"]})
    print(f"{len(parent_ids)} distinct parents", flush=True)
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        parents = {}
        for doc in pool.map(lambda p: _fetch(p, args.cache), parent_ids):
            if not doc or doc.get("missing"):
                continue
            ci = doc.get("cut_inputs") or {}
            parents[doc["id"]] = {
                "points": doc.get("points"),
                "proved": doc.get("proved"),
                "resolved": doc.get("resolved"),
                "track": doc.get("track"),
                "depth": doc.get("depth"),
                "premises": len(ci),
                "unproved": [k for k, v in ci.items() if not v.get("proved")],
            }

    zero_ids = {d["id"] for d in deltas}
    near = []
    for pid, p in parents.items():
        if p["proved"] or not p["premises"]:
            continue
        unproved = p["unproved"]
        if len(unproved) == 1 and unproved[0] in zero_ids:
            near.append({
                "parent": pid, "parent_points": p["points"], "premises": p["premises"],
                "missing": unproved[0], "track": p["track"], "depth": p["depth"],
            })
    near.sort(key=lambda r: -(r["parent_points"] or 0))

    doc = {
        "generated_at": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "pool": args.pool,
        "children": deltas,
        "parents": parents,
        "one_away": near,
    }
    os.makedirs(os.path.dirname(args.out) or ".", exist_ok=True)
    with open(args.out, "w", encoding="utf-8") as fh:
        json.dump(doc, fh, indent=1)

    print(f"\nparents one proof from closing: {len(near)}")
    for r in near:
        print(f"  {r['parent_points']:5d} pts  {r['parent']:46s} "
              f"needs {r['missing']:44s} ({r['premises']} premises, {r['track']})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
