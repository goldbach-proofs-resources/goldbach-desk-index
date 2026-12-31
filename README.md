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
# take a snapshot (full catalogue + available board view + verified imports)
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
| `tasks-*.json` | available board rows (`source`, `available`, `tasks`), including points and assignment phase |
| `verified-imports-*.json` | the authoritative import whitelist (`module -> sha256`) |
| `manifest-*.json` | one-line summary + `sha256` of each file, so a snapshot is verifiable |
| `gaps-main-*.json` | a copy of `research/gaps.json` from `main`, kept next to the catalogue it was checked against |

Snapshots are named by UTC timestamp. Compare `catalogue-*.json` files with
`diff`. Only IDs present with the same statement hash in both catalogues can
change proof status. Additions, removals and changed statements are reported
separately, with the full lists of added and removed IDs. `verify` requires a
nonempty research gap list and exits nonzero for missing or mismatched statements.
Both commands check the ordered manifest digest when present. Plain historical
lists have no digest to detect missing rows.

## Reading current snapshots

Keep the scripts together in `tools/`. They use `desk_http.py` to negotiate
gzip and read either compressed or uncompressed JSON. The commands still
use only the standard library and public endpoints.

The [legacy task list](https://github.com/Goldbach-Proofs/goldbach-web/blob/685b0e160be7f706ff7d7f22ac6796640617c626/deploy/web/handler_get.py#L305-L309)
returns HTTP 410. The snapshot command uses the public
[`/api/task-page?state=available` view](https://github.com/Goldbach-Proofs/goldbach-web/blob/685b0e160be7f706ff7d7f22ac6796640617c626/deploy/web/board.py#L2099-L2183)
in pages of 48. This view can include challenges, parallel assignments and
tasks in an active reward window. An empty view can coexist with a large catalogue.

The manifest counts rows with `assignment: null` as `unassigned`. The board
exposes phases, so the historical `zero_claim` and `pending_verifications`
statistics are `null` in new manifests. Use `tools/closure.py` only with
historical pools containing explicit `active_claims` counts.

The server can change between requests. The tool checks the manifest digest,
page numbers, totals, row counts, catalogue order and visible assignments before
writing. If these checks fail, rerun the snapshot. The pages have no shared
revision token, so changes that preserve these checks can go undetected.

Run the offline tests with `python3 -m unittest discover -s tools -v`.

## Historical live measurements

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

## References: what this repository has verified, and where

Each directory under `references/` is a self-contained note with its own evidence; the one-liners
below are for navigation. Dates are the day the note was last revised.

| directory | what it contains |
| --- | --- |
| `walk-generator/` | The ψ interval-certificate generator: the accepted chain's rows/bank literals reproduced byte-exactly; a new-tier engine; **90.0 % of the new tier's bank digits kernel-verified** (cells 4..12); the part-splitting rules and the memory model; cell 13 is a ≥16 GB item. |
| `interval-lift/` | The 40-line `ℕ → ℝ` lifting layer used by the `[10¹¹,10¹²]` family, plus a counterexample showing that lower/ two-sided bounds cannot be lifted the same way. |
| `trusted-inputs/` | Primary-source verification of the proposed desk inputs: Büthe 2018 Theorem 2 (1.5), (1.6)/(1.7) **including the printed-1423 erratum**, BMOBR Theorem 1.1 and 1.9, BKLNW Table 8/10, and a systematic coverage scan of the AP pool (Theorem 1.9 covers 23 tasks / 55.9k points). |
| `wave-audit-2026-12-05/` | Independent audit of the 12 tasks the desk closed on 2026-12-05: 8/8 accepted cut files statement-identical with 0 banned tokens; one was withdrawn (no file); and the mod-5 engine path is **GRH-based in both branches** (`frozen_on_tail` uses `route1plus_tail_five` below 10^12 and `main_of_grh` above), with the `by decide +kernel` tiles being data checks. |
| `ap-certificate-audit/` | Independent check of the accepted `fd554c12` submission: statement byte-identical (292 chars), 0 banned tokens, proof is a dispatcher over a shared engine. |
| `sites-triage/` | Beyond Goldbach: 11+ problem sites, 413 free tasks — and why none of them is startable today (square-packing's cut children are Bidwell-optimality traps; ntil/quadratic/odd-perfect are research-grade; erdos is a `-v2` audit lottery). |
| `erdos-v2-audit/` | The Erdős `-v2` counterexample lottery, closed negative: p317/p695/p820 frozen statements equal the originals (no p640 mode); p501-v2 is the Glazer comparator challenge and its external `Solution.lean` proves it, but it cannot be ported under the single-file/import policy (69-file / 2.06 MiB closure + 2.15 MiB Flypitch4, version mismatch). |
| `ntil-research/` | No-three-in-line density beyond 3/2: a bounded research attempt with a quantified negative (fold = 3n/2−3, ring = 3n/2−6; fold+swaps give only O(1), four parabolas ≤1.35p, k-sheet masks cap at 6/k ≤ 3/2). |
| `legendre-circle-hardness/` | Compiled hardness proof: `L-legendre-circle-central-gain` + the verified `CirclePeripheralLoss` ⇒ Legendre's conjecture for large n. Quantified: the task needs `W_n ≥ 1.47365·n` (73.68 % of the PNT expectation) in every square window — beyond BHP/RH-DGM. Do not claim. |
| `legendre-sieve-hardness/` | Compiled machine showing the Legendre Richert/rough tasks are parent-strength: floor + two caps ⇒ `π((n²,n²+2n]) ≥ n/(12 log n)`. Quantified blockers: `k₂=2` is Campbell's degenerate endpoint; caps need 2D switching (2–4k lines); floor implies short-interval prime density. |
| `interval-sieve-engine/` | A reusable unconditional interval-sieve theorem in Lean (`IntervalSieveUncond.lean`, built on the verified `CofactorTwoLinearSieve` engine): `#{(n,P)=1} ≤ h/N(P,z) + z²(1+log z)⁴`; the numeric `h/log h` form still needs `N ≥ c log z` (weak route identified, 250–400 lines). |
| `trusted-numerics-consumers/` | 40 task files that become 3–5 line proofs once PR #8253 lands (32 ψ `0.94√x` + 8 AP `x/840`), validated against the actual package files built locally; includes consumer gotchas (`8*10^9` vs `8000000000`, `abs_lt.mp`). |
| `sqrt-proposal/` (inside `trusted-numerics-consumers/`) | Draft `Numerics.ApPsiBmorSqrt` entry (BMOR Theorem 1.9 blanket, built locally) + 27 consumers for the `4√x` tasks; 11 compile, 16 need per-task cast fixes. Proposal only. |
| `blue-ready/`, `blue-proved/` | Local proofs for the 28-task "blue" wave (5 lemmas, 511 pts) written while the named tasks were not yet in `main`'s catalogue (`research/gaps.json`, see discussion #8258); 2 of the 5 were verified by another node through the desk channel first. |
| `walls/` | The "four walls" measurements: kernel budget, explicit constants, Goldbach-equivalence, sifting limit (with later corrections in the discussions). |
| `redteam-2026-12-04/` | 103-statement vacuity/borrowing audit of a merged wave; the two-chain endpoint audit; an independent Python re-implementation of the `tightOK` bit-level certificate (10,303 samples, 0 mismatch); the 33/85 `import Main` (RH-baseline) disclosure. |
| `triage-2026-12-04/` | Four-track triage (no >5× margins, no loopholes) and the "one premise away" table of 20 free parents. |
| `legendre-triage/` | Independent triage of the Legendre sub-site: 0 statement-level reuse, 0 vacuity, 2 red tasks already proved, one lever (the non-importable Migrated sieve corpus). |
| `rough-fifth/` | The rough-fifth family verdict: a compiled certificate that proving any of the ten bounds implies Goldbach; a two-layer feasibility reading and the final source-contract negative (`s ≤ 3`, exact mass 0.29). |
| `buchstab-infra/` | Buchstab decomposition in additive form, 2D→1+1D reduction, exact Mertens product identities and the project's stop-loss conclusion. |
| `farey-u3/` | The `U = 3` Farey cube certificate (two compiled files) and the `task_of_cube` bridge reducing the task to the deep sieve. |
| `buthe-table/` | The 31-row PNT+ `table_1` transcription and the RFC #7470 contributions about which rows the verified chain already subsumes. |
