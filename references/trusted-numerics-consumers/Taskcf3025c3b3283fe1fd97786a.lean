import Mathlib
import ResearchSupport.Numerics.ButheTable1

open scoped BigOperators

theorem Conjectures.Cuts.Taskcf3025c3b3283fe1fd97786a : ∀ (x1 : ℝ), √((10 : ℝ) ^ (16 : ℕ) * (10 : ℝ) ^ (19 : ℕ)) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → x1 - Chebyshev.psi x1 ≤ 0.94 * √x1 := by
  intro x1
  intros
  have hb : (10:ℝ)^10 ≤ √((10 : ℝ) ^ (16 : ℕ) * (10 : ℝ) ^ (19 : ℕ)) := by nlinarith [Real.sq_sqrt (by positivity : (0:ℝ) ≤ (10 : ℝ) ^ (16 : ℕ) * (10 : ℝ) ^ (19 : ℕ)), Real.sqrt_nonneg ((10 : ℝ) ^ (16 : ℕ) * (10 : ℝ) ^ (19 : ℕ))]
  have h := ResearchSupport.Numerics.psi_error_bound_094_table x1 (by linarith [hb]) (by linarith)
  have h' := abs_le.mp h
  linarith [h, h'.1, h'.2, Real.sqrt_nonneg x1]

