# The Legendre site's "brick" tasks are parent-strength (compiled analysis)

2026-12-05, read-only platform work. Companion to `../legendre-circle-hardness/`.

The site offers Richert/rough tasks at 361 points each (`richert-weight-floor`,
`richert-large-factor-cap`, `richert-small-factor-cap`, `rough-two-almost-primes`). This round
built the assembly machine and quantified what they actually imply.

## The machine (`SievePortMachine.lean`, 944 lines, Mathlib only)

Compiled: `EXIT=0`, 59 s, 6.99 GB, axioms `[propext, Classical.choice, Quot.sound]`, no `sorry`.
It proves, unconditionally,

```
W n ≤ π((n², n²+2n]) + Csmall n + Clarge n
```

where `W` is the Richert weighted count and `Csmall`, `Clarge` are the two cap terms. Feeding the
task's floor and both caps through it gives

```
π((n², n²+2n]) ≥ n/(12 log n)
```

i.e. **the floor + the two caps already yield quantitative Legendre** for all large `n`.

## Where each task stops (quantified)

1. **The Richert parameters are at a degenerate endpoint.** For the frozen tasks
   `k₂ = log X / log y = 2`, which is exactly the empty-interval endpoint of Campbell Prop 3.5
   (the paper uses 3.17); the paper's lemma does not apply at `k₂ = 2`.
2. **The caps are tight and need a 2D sieve.** True values are 0.294 and 0.808 versus the required
   0.375 and 0.875 (margins only 1.27× and 1.08×); the 1D linear sieve in short intervals is 3–6×
   the true value. Closing this needs a 2D upper-bound (Iwaniec switching) sieve, 2–4k lines, high
   risk.
3. **The floor / rough-two tasks imply short-interval prime density.** BHP's `x^0.525` does not
   reach `2√x` windows; this is open-problem level.

## Inventory of reusable machinery

92 sieve modules in `verified-imports`, but only two compiled locally; directly usable: Mathlib's
`SelbergSieve` (unconditional Λ² upper sieve) and `TwinPrimes.CofactorTwoLinearSieve` (2,969 lines,
closest to the cap, small modifications). `RoughFifthMass`'s sharp density engine has a Suzuki
precondition and is not unconditional. Missing: an unconditional sharp linear sieve, 2D switching,
and Buchstab.

**Recommendation recorded: do not claim the Richert/rough tasks expecting bricks — they are
parent-strength.** The only sub-parent-strength part is the M1 adaptation of
`CofactorTwoLinearSieve` to interval upper bounds (cap side), which the next round would do.
