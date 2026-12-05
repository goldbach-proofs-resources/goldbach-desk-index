import Mathlib
import ResearchSupport.Numerics.ApPsiBmor

theorem Conjectures.Cuts.Taskf018922cb96b55bc467ee2de : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → (30 : ℕ) < x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → (10000000000 : ℕ) < x3 → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3) := by
  intro x1 x2 x3
  intros
  have hx : (8 * 10 ^ 9 : ℝ) ≤ (x3:ℝ) := by
    have h : (8000000000 : ℝ) ≤ (x3 : ℝ) := by exact_mod_cast ‹(8000000000 : ℕ) ≤ x3›
    norm_num at h ⊢
    linarith
  have h := ResearchSupport.Numerics.bmobr_thm1_1_blanket x1 x2 (x3:ℝ) (by omega) (by omega) (by assumption) hx
  rw [ResearchSupport.Numerics.psiAP_nat_filter] at h
  have h' := abs_lt.mp h
  linarith [h'.1, h'.2]
