/-
  M1: the explicit Selberg upper-bound sieve on a short interval.

  Engine: the locally compiled verified module
  `Conjectures.TwinPrimes.CofactorTwoLinearSieve`, namespace
  `...OAI.Problem337.SelbergOptimal`, which proves the *optimal* finite Selberg
  inequality with explicit logarithmic error for an arbitrary `BoundingSieve`:

    `siftedSum ≤ totalMass / normalizer + z^2 * (1 + log z)^4`
    (`siftedSum_le_log_error`),

  provided the local remainders satisfy
  `|rem (lcm a b)| ≤ 2 ^ #a.primeFactors * 2 ^ #b.primeFactors`.

  This file instantiates that engine on `(A, A+h]`: support `= (A, A+h]`,
  weights `= 1`, density `ν(d) = 1/d`, sieve primes `= P` (a squarefree number,
  e.g. `Nat.primorial z`).  The two remaining elementary inputs are isolated as
  named hypotheses:
  * `IntervalRemBound` — the estimate `|rem d| ≤ 1` for interval support;
  * `NormalizerLower`  — the Mertens-type lower bound `normalizer ≳ log z`.
-/
import CofactorTwoLinearSieve

open scoped BigOperators
open Finset

namespace SievePortM1

noncomputable section

/-- The interval sieve: support `(A, A+h]`, weights `1`, density `ν(d) = 1/d`,
sifted by the prime divisors of the squarefree number `P`. -/
def intervalSieve (A h : ℕ) (P : ℕ) (hP : Squarefree P) : BoundingSieve where
  support := Finset.Ioc A (A + h)
  prodPrimes := P
  prodPrimes_squarefree := hP
  weights := fun _ => 1
  weights_nonneg := by intro n; norm_num
  totalMass := (h : ℝ)
  nu := (⟨fun d : ℕ => ((d : ℝ))⁻¹, by simp⟩ : ArithmeticFunction ℝ)
  nu_mult := by
    constructor
    · show ((1 : ℕ) : ℝ)⁻¹ = 1
      simp
    · intro m n _
      show ((m * n : ℕ) : ℝ)⁻¹ = ((m : ℝ)⁻¹) * ((n : ℝ)⁻¹)
      push_cast
      rw [mul_inv]
  nu_pos_of_prime := by
    intro p hp _
    show (0 : ℝ) < ((p : ℝ))⁻¹
    exact inv_pos.mpr (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime := by
    intro p hp _
    show ((p : ℝ))⁻¹ < 1
    rw [inv_lt_one_iff₀]
    right
    exact_mod_cast hp.one_lt

/-- The elementary interval remainder estimate: the number of multiples of `d`
in `(A, A+h]` differs from `h/d` by at most one. -/
def IntervalRemBound (A h : ℕ) (P : ℕ) (hP : Squarefree P) : Prop :=
  ∀ d : ℕ, 0 < d → |(intervalSieve A h P hP).rem d| ≤ 1

/-- **The explicit interval sieve bound.**  Conditional on the elementary
remainder estimate, the `P`-rough weight of `(A, A+h]` is at most
`h / normalizer + z^2 (1 + log z)^4`. -/
theorem interval_rough_bound (A h : ℕ) (P : ℕ) (hP : Squarefree P)
    (z : ℕ) (hz : 1 ≤ z) (hrem : IntervalRemBound A h P hP) :
    (intervalSieve A h P hP).siftedSum ≤
      (h : ℝ) /
        Conjectures.TwinPrimes.CofactorTwoLinearSieve_aux.OAI.Problem337.SelbergOptimal.normalizer
          (intervalSieve A h P hP) z
        + (z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ 4 := by
  refine Conjectures.TwinPrimes.CofactorTwoLinearSieve_aux.OAI.Problem337.SelbergOptimal.siftedSum_le_log_error
    (intervalSieve A h P hP) hz ?_
  intro a ha b hb
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hP.ne_zero (Nat.zero_dvd.mp (Nat.mem_divisors.mp ha).1)
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hP.ne_zero (Nat.zero_dvd.mp (Nat.mem_divisors.mp hb).1)
  have h1 : |(intervalSieve A h P hP).rem (a.lcm b)| ≤ 1 :=
    hrem (a.lcm b) (Nat.lcm_pos (Nat.pos_of_ne_zero ha0) (Nat.pos_of_ne_zero hb0))
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ a.primeFactors.card * 2 ^ b.primeFactors.card := by
    have h2a : (1 : ℝ) ≤ 2 ^ a.primeFactors.card := one_le_pow₀ (by norm_num)
    have h2b : (1 : ℝ) ≤ 2 ^ b.primeFactors.card := one_le_pow₀ (by norm_num)
    nlinarith
  exact h1.trans h2

end

end SievePortM1
