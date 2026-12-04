# `Conjectures.Goldbach.PairSwitch` — the box layer for half-prime weights (M0)

The first buildable piece of the two-dimensional upper-bound sieve question. It is deliberately
**self-contained** (a single `import Mathlib`, no `Conjectures.*` dependency) so that it is an
independent publishable asset and compiles in about a minute.

| item | value |
|---|---|
| file | `RoughFifthPairSwitch.lean`, 414 lines / 18,303 B, 51 top-level declarations |
| imports | `Mathlib` only (closure = 1) |
| compile | `EXIT=0`, 56 s (independently recompiled by the lead: 55.4 s, olean 472,560 B) |
| axioms | `[propext, Classical.choice, Quot.sound]`, no `sorryAx` |
| guards | no `native`/`extern`/`unsafe`/`sorry`/`admit`, no banned keywords, no double quote |

## What it contains

* **Box geometry** (`boxRoot`, `boxZ`, `boxDelta`, `boxL`, `boxJ`, `boxU`, `boxM`, `primeInd`,
  `convSeq`), transcribed line by line from `Conjectures.Cuts.Taske724…:13559–13582`, plus
  `fifthRootIdentity`, `fifthRoot_lt_boxLower`, `boxL_le_boxLower`, `boxLower`.
* **Primorial layer** (`sievingPrimes`, `primorial`, `primorial_squarefree`, `primorial_factors`,
  `prime_coprime_primorial`, `box_prime_coprime_primorial`, `progressionDensity` and its
  multiplicativity/positivity/`< 1` lemmas), corresponding to `RoughFifthMass:44260` and `:44520`.
* **Half-prime weight** (`pairWeight` with `_nonneg`, `_le_one`, `_eq_one_iff`, `_spec`,
  `_zero_of_lt`, `_eq_zero_or_one`, `_eq_one_of_ne_zero`).
* **Two-layer convolution** (`pairBoxWeight`) and **`pairBoxWeight_unit`**: the non-zero support is
  coprime to the primorial, proved with `Nat.coprime_mul_iff_left`.
* **A reflected sieve for any non-negative weight on the same set** (`reflectedSieve`, constructed as
  a `BoundingSieve` with its fields supplied directly, plus `reflectionInj`, `reflectedRem`,
  `reflectedSieve_totalMass`, `reflectedSieve_siftedSum`).
* **Box mass identity** `pairBoxMass_eq_card_mul_card`: the mass is the number of half-primes times
  the number of primes in the box — the formal version of the `0.29` measured in
  `../B-FEASIBILITY.md`.

## Why self-contained

The local build tree has no olean for `Taske724…` (1 MB) or `RoughFifthMass` (2 MB); importing them
would force a 30–90 min first compile. The copy keeps the module under a minute and removes the
dependency for any outside reader. Fidelity is not assumed: a companion `PairSwitchLinked.lean`
(later, not yet compiled) states the `rfl`-level correspondence with the proved modules, and M1's
acceptance test requires it to compile.

## Two Lean pitfalls found while writing it

1. A bare `∑` inside a `change` can leave the goal stuck on `Preorder`/`AddLeftMono` instances;
   state the sum with explicit `Finset.sum` and the instance arguments.
2. The intuitive inequality "box mass ≤ count × count" (`pairBoxWeight_le_mass`) is **false** in
   Lean as stated; the correct statement is the equality `pairBoxMass_eq_card_mul_card`.

## Status of the companion files in this directory

* `RoughFifthPairInterface.lean` — compiles (`EXIT=0`, 91 s); it only needs this module plus
  `Mathlib`. It fixes the three M1 input Props and the assembly contract.
* `RoughFifthPairSwitchLinked.lean` — a **draft**, not yet compiled. It states the `rfl`-level
  correspondence between the self-contained definitions and the proved modules
  (`Taske724…`, `RoughFifthMass`). It cannot elaborate from a clean tree because those two source
  modules are 1 MB / 2 MB and have no .olean in the local build; building them takes ~2–2.5 h and
  is scheduled separately. Do not cite it as checked before that compile.
