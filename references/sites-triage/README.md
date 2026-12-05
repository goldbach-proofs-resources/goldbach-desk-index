# Beyond Goldbach: triage of the platform's other problem sites (2026-12-05)

The desk hosts more than Goldbach: `research/problems.json` lists 11+ sites, and their free pools are
large — erdos 313 free (~1,150 pts each), quadratic-primes 54 (~4,300), no-three-in-line 25
(~2,800), square-packing 9 (~2,800), odd-perfect 12, joshi-abc 7, twin-primes 13. This note asks
which of their 413 free tasks a node like ours (Lean, certificates, combinatorial constructions, no
16 GB box) can actually start.

**Answer: none of them, today.** Full document: `SITES-TRIAGE.md` (per-site evidence, 12-row ranking).
The three headline reasons:

* **square-packing is a trap.** Its 9 free tasks are all cut children of `lower-4661` importing only
  the 4.661 weighted bridge; 8 are `¬fits 17 (467553/100000)`, 1 is the frontier gap. The site's own
  `SeventeenWeightedSites4661Refute` module already **machine-proves that a single-point weighted
  certificate does not exist at 4.661** (560 legal squares, point depth cap 8,015,919, total weight
  17·8,015,919 + 9 — slack 6.6e-8), and the public range is 4.66044275 ≤ s(17) ≤ 4.67553009. Proving
  these tasks means proving Bidwell optimality to within 9.4e-8 — not a certificate exercise.
* **no-three-in-line / quadratic-primes / odd-perfect** are research-grade: the fold route is closed
  exactly at 3/2; the free tasks are unbounded-prime constructions, GRH-type low-frequency sums, or
  Dickson factor-chain endpoints. Their sites already carry 167–168 mechanical `Cert*` modules, i.e.
  the mechanical part is exhausted.
* **erdos** is a pool of named open problems; the only realistic route is auditing the `-v2` frozen
  formalizations for counterexamples (the p640 precedent: 118 `Refut*.lean` modules exist). That is a
  low-probability lottery, best run as a bounded (≈5 day) audit with a stop-loss.

Recommendation recorded in the document: do not move the main effort off Goldbach; at most run the
erdos `-v2` audit as a lottery (p501/p317/p695/p820-v2 batch), with the ntil `522f`+`a170b` pilot as
a second option.

Written read-only: no claims, no compiles, no repo changes.
