import Mathlib
import ResearchSupport.Numerics.ApPsiBmorSqrt

theorem Conjectures.Cuts.Task69c32d27a631ecd4a4cd9d69 : ∀ (x1 : ℕ), (10 : ℕ) ^ (12 : ℕ) ≤ x1 → |∑ x3 ∈ Finset.range (x1 + (1 : ℕ)) with Nat.Prime x3, Real.log ↑x3 - ↑x1| ≤ ↑x1 / ((8400 : ℝ) * Real.log ↑x1) - (Real.log (4 : ℝ) * √↑x1 + (2 : ℝ) * ↑x1 ^ (1 / 3 : ℝ) * Real.log ↑x1 + (3 : ℝ) * Real.log ↑x1) := by
  intro x1 x2 x3
  intros
  have hxlo : (1:ℝ) ≤ (x3:ℝ) := by
    have h : (1:ℕ) ≤ x3 := by omega
    exact_mod_cast h
  have hxhi : (x3:ℝ) ≤ (10:ℝ)^13 := by
    have h : x3 ≤ (10:ℕ)^13 := by omega
    exact_mod_cast h
  have h := ResearchSupport.Numerics.bmobr_thm1_9_blanket x1 x2 (x3:ℝ) (by omega) (by omega) (by assumption) hxlo hxhi
  rw [ResearchSupport.Numerics.psiAP_nat_filter] at h
  have h' := abs_le.mp h
  linarith [h, h'.1, h'.2, Real.sqrt_nonneg (x3:ℝ), Real.log_nonneg (by linarith : (1:ℝ) ≤ (x3:ℝ))]
