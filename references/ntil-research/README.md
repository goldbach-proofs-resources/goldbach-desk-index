# No-three-in-line density beyond 3/2: a quantified research attempt (2026-12-05)

The `no-three-in-line` site offers a 4,704-point parent (`density-gain`) and 25 free children
(2,674–4,704) asking for a construction with density strictly above `3/2` on unbounded prime
grids. This note records a bounded research attempt (3 days, `NTIL-RESEARCH.md` + scripts/data):
it did **not** find such a construction, and it quantifies exactly where the three natural routes
stop.

## Why 3/2 is exact, not lossy

* the closed fold route gives `3(p−1) = 3n/2 − 3` points;
* the four-sheet ring route gives `6(p−1) = 3n/2 − 6`.

So 3/2 is missed only by an `O(1)` point count, not by a linear loss — there is no room to absorb a
gap into a constant.

## The three upgrade routes, quantified

1. **fold + local swaps**: the net gain over `p = 41..97` is 13–21 points — `O(1)`, not growing
   with `p`. The best this route can give is `3/2 + O(1/p)`.
2. **four translated parabolas**: the `2p` candidate points carry superlinearly many integer
   collinear triplets (833 at `p = 97`, `T/p = 8.6` and growing); the deletion lemma is
   accounting-negative for `p ≥ 13`, and the measured maximum cap is `≤ 1.35p`.
3. **k-sheet ring masks** (`k = 2..9`): exhaustive search gives `m(k) = 6` for every `k`, so the
   density is `6/k ≤ 3/2` with equality only at `k = 4` — even the current record construction
   stays at 3/2.

## Small-prime search

For `p = 5..97` every grid does admit sets of size `> 1.5p` (at `p = 5` even `2p`), but the
heuristic here only reaches `1.55–1.60p`, and the `2p` values for `p ≤ 73` are external SAT/GPU
per-`n` results that cannot be uniformized into a construction family.

## What *is* provable

Not a `>3/2` construction (the task), but a **barrier**: `RingMaskSix.lean` (finite enumeration)
plus a `RingUpperBound` à la HJSW, about 600–1000 lines / 1–2 weeks. That would delimit the
current ring family, not refute the open problem.

Recommendation recorded: do not claim the site's free tasks on the strength of this attempt; the
`>3/2` construction remains open.
