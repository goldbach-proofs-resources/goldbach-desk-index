import Mathlib
import ResearchSupport.Numerics.ButheTable1

open scoped BigOperators

theorem Conjectures.Cuts.Tasked413d7558e2a025ed8c5443 : ∀ (x1 : ℝ), ((10 : ℝ) ^ (10 : ℕ) + (10 : ℝ) ^ (19 : ℕ)) / (2 : ℝ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1 := by
  intro x1
  intros
  have h := ResearchSupport.Numerics.psi_error_bound_094_table x1 (by linarith) (by linarith)
  have h' := abs_le.mp h
  linarith [h, h'.1, h'.2, Real.sqrt_nonneg x1]
