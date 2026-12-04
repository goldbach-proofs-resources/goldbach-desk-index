import Mathlib
import Conjectures.Goldbach.RoughFifthPairSwitch

/-!
# M1 interface — the three analytic inputs of the two-layer semiprime switch

This module fixes the *contract* that the M1 development has to discharge. It
contains no proofs: every declaration is a `Prop`-valued definition describing one
of the three analytic inputs, plus the statement of the final assembly.

The plan, in one line: the count of `N = p + a * b * c` configurations with the box
prime `a` in box `j` is bounded by the sifted sum of `pairSieve N j he`; that sifted
sum is at most (total mass of the box) times (the upper sieve density) plus the
remainder sum; the remainder sum is controlled by the equidistribution input; and
the total mass is controlled by the counting input. Comparing with the lower bound
for the number of candidates then gives the three-factor budget.

The three inputs are:

* `PairMassBound c` — the counting input (`massBound₂`): total box mass below
  `c * (N / 3 / log N)`. This is where the numerical constant lives, and where the
  loss factor of the method has to be pushed below `1.4` to reach the target.
* `PairDistribution A` — the equidistribution input (`boxDistribution₂`): the
  remainder of every box in every relevant progression is small on average.
* `PairSiftedSumUpper eps` — the upper sieve input: each box sifted sum is at most
  its mass times the upper density plus the remainder sum. Its proof should be a
  transcription of the verified arbitrary-weight upper Rosser bound.
-/

open Finset
open scoped BigOperators

namespace Conjectures.Goldbach.PairSwitch

/-- The candidate set of the fifth-rough problem (restated locally). -/
def GoldbachRoughFifthCandidate (N : ℕ) : Finset ℕ :=
  (range N).filter fun p =>
    p.Prime ∧ N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p ∧ N < (N - p).minFac ^ 5

/-- Cutoff of the sieving primorial: the ninth twentieth power of the target. -/
noncomputable def level (N : ℕ) : ℕ := ⌊(N : ℝ) ^ (9 / 20 : ℝ)⌋₊

/-- Counting input: the total mass of all boxes is at most `c * (N / 3 / log N)`. -/
def PairMassBound (c : ℝ) : Prop :=
  ∀ᶠ N : ℕ in Filter.atTop, ∀ he : Even N,
    (∑ j ∈ range (boxJ N), pairBoxMass N j) ≤ c * ((N : ℝ) / 3 / Real.log N)

/-- Equidistribution input: for every box, the remainder summed over the divisors of
the primorial below the cutoff is bounded by `K * N / (log N) ^ A`. -/
def PairDistribution (A K : ℝ) : Prop :=
  0 < A ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ he : Even N, ∀ j : ℕ,
    (∑ d ∈ (Icc 1 (level N)).filter (fun d => d ∣ primorial N),
      |(pairSieve N j he).rem d|) ≤ K * (N : ℝ) / (Real.log N) ^ A

/-- Upper sieve input: the sifted sum of a box is at most its mass times the upper
density `density`, plus the remainder sum. -/
def PairSiftedSumUpper (density : ℕ → ℝ) (K A : ℝ) : Prop :=
  0 < A ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ he : Even N, ∀ j : ℕ,
    (pairSieve N j he).siftedSum ≤
      pairBoxMass N j * density N +
        ∑ d ∈ (Icc 1 (level N)).filter (fun d => d ∣ primorial N),
          |(pairSieve N j he).rem d|

/-- Lower bound for the candidate count, in the form produced by the verified
lower sieve: eventually the number of candidates is at least `k` times `scale`. -/
def CandidateLowerBound (k : ℝ) (scale : ℕ → ℝ) : Prop :=
  0 < k ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ he : Even N,
    k * scale N ≤ ((GoldbachRoughFifthCandidate N).card : ℝ)

/-- Assembly contract: if the counting input, the upper sieve input and the
candidate lower bound hold with `c * (amplitude / s) < theta * k`, then the
three-factor count is eventually at most `theta` times the candidate count. -/
def ThreeFactorAssembly (theta c k : ℝ) (density scale : ℕ → ℝ) : Prop :=
  c * (k / theta) < k ∧
    ∀ᶠ N : ℕ in Filter.atTop, ∀ he : Even N,
      (∑ j ∈ range (boxJ N), pairBoxMass N j) * density N ≤
        theta * ((GoldbachRoughFifthCandidate N).card : ℝ)

end Conjectures.Goldbach.PairSwitch
