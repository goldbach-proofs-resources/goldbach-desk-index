import Mathlib
import ResearchSupport.Numerics.ApPsiBmorSqrt

theorem Conjectures.Cuts.Task6d0e85b5f6b7095cf41985dc : have x1 : ℕ → ℕ → ℕ → ℝ := fun (x1 x2 x3 : ℕ) => ∑ x4 ∈ Finset.range (x3 + (1 : ℕ)) with x4 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x4; have x2 : ℕ → ℝ := fun (x2 : ℕ) => (4 : ℝ) * √↑x2 + Real.log ↑x2; ∀ (x3 x4 x5 : ℕ), (3 : ℕ) ≤ x3 → x3 ≤ (105 : ℕ) → x4 < x3 → x4.Coprime x3 → (10 : ℕ) ^ (10 : ℕ) ≤ x5 → x5 ≤ (10 : ℕ) ^ (12 : ℕ) → (10000 : ℕ) ∣ x5 → ↑(Min.min (x5 + (10000 : ℕ)) ((10 : ℕ) ^ (12 : ℕ))) / ↑x3.totient - x2 x5 ≤ x1 x3 x4 x5 := by
  intro x1 x2 x3
  intros
  have hxlo : (1:ℝ) ≤ (x3:ℝ) := by
    have hl : ((ℝ := fun (x2 : ℕ) => (4 : ℝ) * √↑x2 + Real.log ↑x2; ∀ (x3 x4 x5 : ℕ), (3 : ℕ)) : ℝ) ≤ (x3:ℝ) := by exact_mod_cast ‹ℝ := fun (x2 : ℕ) => (4 : ℝ) * √↑x2 + Real.log ↑x2; ∀ (x3 x4 x5 : ℕ), (3 : ℕ) ≤ x3›
    norm_num at hl ⊢
    linarith
  have hxhi : (x3:ℝ) ≤ (10:ℝ)^13 := by
    have hu : (x3:ℝ) ≤ (((105 : ℕ)) : ℝ) := by exact_mod_cast ‹x3 ≤ (105 : ℕ)›
    norm_num at hu ⊢
    linarith
  have h := ResearchSupport.Numerics.bmobr_thm1_9_blanket x1 x2 (x3:ℝ) (by omega) (by omega) (by assumption) hxlo hxhi
  rw [ResearchSupport.Numerics.psiAP_nat_filter] at h
  have h' := abs_le.mp h
  linarith [h, h'.1, h'.2, Real.sqrt_nonneg (x3:ℝ), Real.log_nonneg (by linarith : (1:ℝ) ≤ (x3:ℝ))]
