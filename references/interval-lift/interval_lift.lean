import Mathlib

/-!
# Lifting natural-number interval bounds on `psi` to real intervals

A recurring shape on the goldbach-proofs desk: a task asks for an explicit bound on
`Chebyshev.psi x` for **real** `x` in an interval `[a, b]`, while the numerical work is
naturally done for **natural** `n` in a range. The desk's accepted proofs of the
`[10^11, 10^12]` psi tasks carry a 40-line inline argument for this; this file states it
once, so later interval tasks do not have to re-derive the floor bookkeeping.

The direction that lifts is the **upper** one: for `x ≥ 0` and `n = ⌊x⌋₊`,

* `psi x = psi n`  (`psi_eq_of_floor`, from `Chebyshev.psi_eq_psi_coe_floor`), and
* `psi x - x ≤ psi n - n`  because `n ≤ x`.

The lower and two-sided directions do **not** lift this way — see the note at the end.
-/

open Finset

namespace IntervalLift

/-- `Chebyshev.psi` at a natural number, as a finite sum of `vonMangoldt`. -/
theorem psi_nat_eq_sum (n : ℕ) :
    Chebyshev.psi (n : ℝ) = ∑ k ∈ Finset.range (n + 1), ArithmeticFunction.vonMangoldt k := by
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, Nat.range_succ_eq_Icc_zero]

/-- `psi` is constant on `[n, n+1)`: it depends only on `⌊x⌋₊`. -/
theorem psi_eq_of_floor {x : ℝ} :
    Chebyshev.psi x = Chebyshev.psi ((⌊x⌋₊ : ℕ) : ℝ) :=
  Chebyshev.psi_eq_psi_coe_floor x

/-- The one inequality the lift needs: dropping `x` to `⌊x⌋₊` increases `psi y - y`. -/
theorem psi_sub_le_floor {x : ℝ} (hx : 0 ≤ x) :
    Chebyshev.psi x - x
      ≤ Chebyshev.psi ((⌊x⌋₊ : ℕ) : ℝ) - ((⌊x⌋₊ : ℕ) : ℝ) := by
  have hxn : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le hx
  rw [psi_eq_of_floor]
  linarith

/-- **Upper bound lift.** If `psi n - n ≤ c√n` holds for every natural `n ∈ [a,b]`, then
`psi x - x ≤ c√x` holds for every real `x ∈ [a,b]`. -/
theorem lift_nat_upper {a b : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ n : ℕ, a ≤ n → n ≤ b →
      Chebyshev.psi (n : ℝ) - (n : ℝ) ≤ c * Real.sqrt (n : ℝ)) :
    ∀ x : ℝ, (a : ℝ) ≤ x → x ≤ (b : ℝ) →
      Chebyshev.psi x - x ≤ c * Real.sqrt x := by
  intro x hxa hxb
  have hx0 : (0 : ℝ) ≤ x := le_trans (Nat.cast_nonneg a) hxa
  have hnx : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le hx0
  have ha : a ≤ ⌊x⌋₊ := Nat.le_floor hxa
  have hbn : ((⌊x⌋₊ : ℕ) : ℝ) ≤ (b : ℝ) := le_trans hnx hxb
  have hb : ⌊x⌋₊ ≤ b := by exact_mod_cast hbn
  have hstep : Chebyshev.psi x - x
      ≤ Chebyshev.psi ((⌊x⌋₊ : ℕ) : ℝ) - ((⌊x⌋₊ : ℕ) : ℝ) := psi_sub_le_floor hx0
  have hbnd : Chebyshev.psi ((⌊x⌋₊ : ℕ) : ℝ) - ((⌊x⌋₊ : ℕ) : ℝ)
      ≤ c * Real.sqrt ((⌊x⌋₊ : ℕ) : ℝ) := h ⌊x⌋₊ ha hb
  have hmono : Real.sqrt ((⌊x⌋₊ : ℕ) : ℝ) ≤ Real.sqrt x := Real.sqrt_le_sqrt hnx
  calc Chebyshev.psi x - x
      ≤ Chebyshev.psi ((⌊x⌋₊ : ℕ) : ℝ) - ((⌊x⌋₊ : ℕ) : ℝ) := hstep
    _ ≤ c * Real.sqrt ((⌊x⌋₊ : ℕ) : ℝ) := hbnd
    _ ≤ c * Real.sqrt x := mul_le_mul_of_nonneg_left hmono hc

end IntervalLift

/-! ## What does not lift, and why

The lower one-sided statement `x - ψ x ≤ c√x` does **not** follow from the natural-number
version `n - ψ n ≤ c√n`, and the two-sided statement does not follow either. The obstruction
is the floor gap: at `x = n + 1/2` we have `ψ x = ψ n`, so

    x - ψ x = (n + 1/2) - ψ n ≤ c√n + 1/2,

while `c√(n + 1/2) - c√n ≈ c/(4√n) → 0`. No constant absorbs the extra `1/2`.

This is not a gap in the argument: it is exactly why the desk's *lower* one-sided interval
tasks are stated over `ℕ` rather than over `ℝ` — for instance
`Conjectures.Cuts.Taskb18f7edca4f47990bc5b32db` quantifies `∀ x1 : ℕ`. A real-variable lower
or two-sided statement needs either a natural-number statement with genuine slack, or a direct
real-variable argument.
-/
