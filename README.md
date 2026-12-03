# goldbach-desk-index

Offline index, snapshot and diff tooling for the [goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs) desk.

The desk exposes a public catalogue but no dump and no history. That means:
you cannot see what got proved since you last looked without asking the desk
again, and you cannot join the catalogue to the `lean/Conjectures/Cuts/*.lean`
modules without hitting the per-task endpoint. Both are avoidable, because the
catalogue ships a SHA-256 per statement and the task ids are derived from the
statements.

This repository is the small amount of glue that makes that work, plus a few
timestamped snapshots so that anyone can diff against a known state.

## Quickstart

```sh
# take a snapshot (catalogue + task pool + verified-imports whitelist)
python3 tools/desk_index.py snapshot --out data

# summarise the newest snapshot
python3 tools/desk_index.py status --dir data

# check that a checkout's research/gaps.json really matches the catalogue it names
python3 tools/desk_index.py verify --gaps path/to/research/gaps.json --dir data

# what got proved between two snapshots
python3 tools/desk_index.py diff data/catalogue-A.json data/catalogue-B.json

# turn raw statements into cut child ids (useful when writing a cut)
python3 tools/desk_index.py ids --statements statements.json
```

Stdlib only, no credentials, read-only public endpoints, retries built in
(the desk API returns transient timeouts / SSL EOF / HTTP 429).

## What is in `data/`

| file | contents |
| --- | --- |
| `catalogue-*.json` | every gap with `proved` / `resolved` / `refuted` / `claims_closed` and its statement hash |
| `tasks-*.json` | the claimable pool at that moment (`available`, `points`, `active_claims`, `pending_verifications`) |
| `verified-imports-*.json` | the authoritative import whitelist (`module -> sha256`) |
| `manifest-*.json` | one-line summary + `sha256` of each file, so a snapshot is verifiable |
| `gaps-main-*.json` | a copy of `research/gaps.json` from `main`, kept next to the catalogue it was checked against |

Snapshots are named by UTC timestamp. They are data, not code: keep the newest
one, diff against the others.

## Verified against the live desk

At 2026-12-03T03:30Z:

- `verify` reproduced **1261 / 1261** statement hashes from `research/gaps.json`
  against a catalogue built from a *newer* revision, i.e. statement text is stable.
- `ids` reproduced the published child id `L-goldbach-cut-ebf511cdc6b71fc3dcca84cd`
  for its statement, byte for byte.
- `snapshot` saw 4,971 catalogue entries (2,522 proved, 2,623 resolved,
  **96 refuted**), 1,288 claimable tasks (601 with zero active claims, 1 pending
  verification) and 6,545 whitelisted modules.

## The two hashes, and the trap

```python
statement_sha256 = sha256(statement)                       # raw bytes, no processing
child_id         = "L-goldbach-cut-" + sha256("goldbach\n" + statement)[:24]
```

`statement` is the exact string in the catalogue / `read_task` payload,
including its newlines and indentation. **Do not collapse whitespace first.**
Statements that start with `by\n  classical\n  exact\n    let ...` are
multi-line; squeezing them breaks the hash for every one of those, which is how
you get a plausible-looking but wrong join (1085/1261 instead of 1261/1261).

See [`NOTES.md`](NOTES.md) for the measured numbers, the endpoint situation, and
one tempting misreading of `depends_on` that costs an afternoon if you find it
the hard way.

## Scope

Nothing here decides anything about mathematics. It indexes what the desk
already says, so that triage and reachability checks can run offline, and so
that "what changed since yesterday" is a `diff` instead of a sweep.

## Where the board stands

[`TRIAGE.md`](TRIAGE.md) is the map: every track on the desk with its zero-claim
count, a verdict, and the specific missing piece with numbers. Read it before
picking a target — its whole purpose is to stop the next run from re-deriving the
same walls.

## Reachability: what is one proof away

`tools/closure.py` walks the cut tree from the zero-claim pool via
`/api/task?lemma=`, and reports parents whose cut has exactly one unproved
premise — i.e. the tasks where a single submission both scores the premise and
closes an ancestor. The current answer is in [`REACHABILITY.md`](REACHABILITY.md)
and `data/closure-*.json`: **2 parents out of 58** reachable from the 600
zero-claim tasks (2,772 and 2,409 points). The endpoint is rate limited, so the
crawler caches every response and backs off.
