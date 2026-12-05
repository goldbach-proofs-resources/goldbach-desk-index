import Mathlib
import ResearchSupport.Numerics.ButheTable1

open scoped BigOperators

theorem Conjectures.Cuts.Taskb731fc55779d7b5571ba52a2 : ∀ (x1 : ℝ), √((10 : ℝ) ^ (12 : ℕ) * (10 : ℝ) ^ (13 : ℕ)) ≤ x1 → x1 ≤ (10 : ℝ) ^ (13 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 := by
  intro x1
  intros
  have hb : (10:ℝ)^10 ≤ √((10 : ℝ) ^ (12 : ℕ) * (10 : ℝ) ^ (13 : ℕ)) := by nlinarith [Real.sq_sqrt (by positivity : (0:ℝ) ≤ (10 : ℝ) ^ (12 : ℕ) * (10 : ℝ) ^ (13 : ℕ)), Real.sqrt_nonneg ((10 : ℝ) ^ (12 : ℕ) * (10 : ℝ) ^ (13 : ℕ))]
  have h := ResearchSupport.Numerics.psi_error_bound_094_table x1 (by linarith [hb]) (by linarith)
  have h' := abs_le.mp h
  linarith [h, h'.1, h'.2, Real.sqrt_nonneg x1]

