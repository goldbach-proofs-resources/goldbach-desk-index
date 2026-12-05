import Mathlib
import ResearchSupport.Numerics.ButheTable1

open scoped BigOperators

theorem Conjectures.Cuts.Taskb0825e6604efcdfa590e1f2c : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → (10 : ℝ) ^ (12 : ℕ) < x1 → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1 := by
  intro x1
  intros
  constructor
  · have h := ResearchSupport.Numerics.psi_error_bound_094_table x1 (by linarith) (by linarith)
    have h' := abs_le.mp h
    linarith [h, h'.1, h'.2, Real.sqrt_nonneg x1]
  · linarith

