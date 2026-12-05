import Mathlib
import ResearchSupport.Numerics.ButheTable1

open scoped BigOperators

theorem Conjectures.Cuts.Taskcae381bd0714d9cb12994231 : ∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) * √(10 : ℝ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (13 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 := by
  intro x1
  intros
  have hs : (1:ℝ) ≤ √(10:ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have h := ResearchSupport.Numerics.psi_error_bound_094_table x1 (by linarith [hs]) (by linarith)
  have h' := abs_le.mp h
  linarith [h, h'.1, h'.2, Real.sqrt_nonneg x1]

