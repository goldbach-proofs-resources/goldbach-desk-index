# Legendre sub-site: an independent triage (2026-12-05)

Scope: the 21 open tasks of the `legendre` sub-site opened by PR #8115 (parent
`L-legendre-endpoint`, every consecutive-square window contains a prime). Pure paper work: no Lean
compilation, no claims, no submissions. Full document: `LEGENDRE-TRIAGE.md`.

## Headline results

* **0 tasks are reachable by statement-level reuse.** The whitelist (6,689 modules, all
  `Conjectures.*`) contains no `Campbell` / `Richert` / `Kuhn` module; searching the 6,425 local
  modules for the window shape `Finset.Ioc (n²) (n²+2n)` finds no statement (only two ring
  identities `(n+1)² = n²+2n+1` inside a different problem).
* **0 vacuity/loophole hits** (R1/R2/R3 on all 21 frozen statements). Four near-misses are listed;
  notably `red-a-exact-divisor-model` is *by design* bypassable (the exact-divisor condition
  decouples from prime mass), which makes it constructible rather than vacuous.
* **The red team is not "deliberately false".** Of the original 23 tasks, 2 red tasks are already
  proved and registered as modules (`Conjectures.Legendre.RedAThetaRemainderModel`,
  `...RedBThetaLargeModuli`); the remaining 2 red-A are "existential model" tasks (constructible in
  principle) and the 4 red-B are conditional on an empty window — refuting one would be a Legendre
  counterexample.
* **The one lever** is not in this site: porting the `Migrated` Kuhn/Richert/linear-sieve corpus
  (29,621 lines, outside the whitelist, not importable) into importable modules would unlock the
  six tasks that share it (#6, #7, #9, #17, #18, #19). Everything else needs explicit-formula,
  minor-arc or zero-band machinery that the verified corpus does not have.

## Two factual corrections for future readers

* task points are **67** in the list endpoint and **69** in `/api/task` (the PR text's "51" is stale);
* the per-problem API path is `/goldbach/problems/legendre/api/task?lemma=<id>` — the bare
  `/goldbach/api/task` returns 404 for these ids.

Evidence is reproducible from the caches under `proofs/atom-hunt/legendre/cache/` in the working
workspace (API snapshots and the raw `research/notes/勒让德猜想.md`, `LegendreOpening.lean`).

## Community correction (2026-12-05 02:48Z, tuatui)

Our triage marked `L-legendre-red-a-major-arc-model` "undecided, likely true (constructible model)".
A community reply proves it is a **trap**: assuming the frozen statement for one `n` and taking
`Q = ⌊(log n)²⌋`, the lcm bound `lcm(1..Q) > 6n` turns the model into the open prime-gap bound
`min(p − p_prev, p_next − p) < 6√p` for all large `p`. So the remaining "constructible in principle"
red-A task is closed off as well — no red-A task is a genuine model-construction target.
The other red-A (`red-a-exact-divisor-model`) remains the only near-term candidate, and it needs the
sieve main term (see the main document).
