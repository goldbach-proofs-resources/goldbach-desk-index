import Mathlib
import ResearchSupport.Numerics.ApPsiBmorSqrt

theorem Conjectures.Cuts.Taska27ac046d59fdce26986bd25 : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Even x1 → ¬Odd (x1 / (2 : ℕ)) → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (10 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → x3 ≤ (10 : ℕ) ^ (11 : ℕ) → |∑ x13 ∈ Finset.range (x3 + (1 : ℕ)) with x13 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x13 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3 := by
  intro x1 x2 x3
  intros
  have hxlo : (1:ℝ) ≤ (x3:ℝ) := by
    have hl : (((10 : ℕ) ^ (10 : ℕ)) : ℝ) ≤ (x3:ℝ) := by exact_mod_cast ‹(10 : ℕ) ^ (10 : ℕ) ≤ x3›
    norm_num at hl ⊢
    linarith
  have hxhi : (x3:ℝ) ≤ (10:ℝ)^13 := by
    have hu : (x3:ℝ) ≤ (((10 : ℕ) ^ (12 : ℕ)) : ℝ) := by exact_mod_cast ‹x3 ≤ (10 : ℕ) ^ (12 : ℕ)›
    norm_num at hu ⊢
    linarith
  have h := ResearchSupport.Numerics.bmobr_thm1_9_blanket x1 x2 (x3:ℝ) (by omega) (by omega) (by assumption) hxlo hxhi
  rw [ResearchSupport.Numerics.psiAP_nat_filter] at h
  have h' := abs_le.mp h
  linarith [h, h'.1, h'.2, Real.sqrt_nonneg (x3:ℝ), Real.log_nonneg (by linarith : (1:ℝ) ≤ (x3:ℝ))]
