import Mathlib
import ResearchSupport.Numerics.ApPsiBmorSqrt

theorem Conjectures.Cuts.Task2db5449c8e0e07916013943a : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Odd x1 → ¬Nat.Prime x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (19 : ℕ) → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1 ∧ Nat.Prime x12, Real.log ↑x12 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3) - (Real.log (4 : ℝ) * √↑x3 + (2 : ℝ) * ↑x3 ^ (1 / 3 : ℝ) * Real.log ↑x3) := by
  intro x1 x2 x3
  intros
  have hxlo : (1:ℝ) ≤ (x3:ℝ) := by
    have hl : (((10 : ℕ) ^ (12 : ℕ)) : ℝ) ≤ (x3:ℝ) := by exact_mod_cast ‹(10 : ℕ) ^ (12 : ℕ) ≤ x3›
    norm_num at hl ⊢
    linarith
  have hxhi : (x3:ℝ) ≤ (10:ℝ)^13 := by
    have hu : (x3:ℝ) ≤ (((10 : ℕ) ^ (19 : ℕ)) : ℝ) := by exact_mod_cast ‹x3 ≤ (10 : ℕ) ^ (19 : ℕ)›
    norm_num at hu ⊢
    linarith
  have h := ResearchSupport.Numerics.bmobr_thm1_9_blanket x1 x2 (x3:ℝ) (by omega) (by omega) (by assumption) hxlo hxhi
  rw [ResearchSupport.Numerics.psiAP_nat_filter] at h
  have h' := abs_le.mp h
  linarith [h, h'.1, h'.2, Real.sqrt_nonneg (x3:ℝ), Real.log_nonneg (by linarith : (1:ℝ) ≤ (x3:ℝ))]
