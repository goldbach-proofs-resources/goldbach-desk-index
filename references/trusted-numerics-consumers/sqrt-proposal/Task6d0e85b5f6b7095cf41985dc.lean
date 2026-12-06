import Mathlib
import ResearchSupport.Numerics.ApPsiBmorSqrt

theorem Conjectures.Cuts.Task6d0e85b5f6b7095cf41985dc : have x1 : ℕ → ℕ → ℕ → ℝ := fun (x1 x2 x3 : ℕ) => ∑ x4 ∈ Finset.range (x3 + (1 : ℕ)) with x4 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x4; have x2 : ℕ → ℝ := fun (x2 : ℕ) => (4 : ℝ) * √↑x2 + Real.log ↑x2; ∀ (x3 x4 x5 : ℕ), (3 : ℕ) ≤ x3 → x3 ≤ (105 : ℕ) → x4 < x3 → x4.Coprime x3 → (10 : ℕ) ^ (10 : ℕ) ≤ x5 → x5 ≤ (10 : ℕ) ^ (12 : ℕ) → (10000 : ℕ) ∣ x5 → ↑(Min.min (x5 + (10000 : ℕ)) ((10 : ℕ) ^ (12 : ℕ))) / ↑x3.totient - x2 x5 ≤ x1 x3 x4 x5 := by
  intro f1 f2 x3 x4 x5 h3 h105 hlt hcop h10 h12 hdiv
  change ((Min.min (x5 + (10000:ℕ)) ((10:ℕ)^(12:ℕ)) : ℕ) : ℝ) / (x3.totient:ℝ) - ((4:ℝ) * √(x5:ℝ) + Real.log (x5:ℝ)) ≤
      ∑ x ∈ Finset.range (x5 + (1:ℕ)) with x % x3 = x4 % x3, ArithmeticFunction.vonMangoldt x
  have hphi : (0:ℝ) < (x3.totient:ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < x3))
  have hphi1 : (1:ℝ) ≤ (x3.totient:ℝ) := by
    have h1 : 1 ≤ x3.totient := Nat.succ_le_iff.mpr (Nat.totient_pos.mpr (by omega : 0 < x3))
    exact_mod_cast h1
  have hx1 : (1:ℝ) ≤ (x5:ℝ) := by exact_mod_cast (by omega : 1 ≤ x5)
  have hx13 : (x5:ℝ) ≤ (10:ℝ)^13 := by
    have hu : (x5:ℝ) ≤ (((10:ℕ)^(12:ℕ) : ℕ) : ℝ) := by exact_mod_cast h12
    norm_num at hu ⊢
    linarith
  have h := ResearchSupport.Numerics.bmobr_thm1_9_blanket x3 x4 (x5:ℝ) (by omega) (by omega) hcop hx1 hx13
  rw [ResearchSupport.Numerics.psiAP_nat_filter] at h
  have h' := abs_le.mp h
  have hsqrt : (100000:ℝ) ≤ √(x5:ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have h : ((100000:ℝ)^2) ≤ (x5:ℝ) := by
      norm_num
      exact_mod_cast h10
    exact h
  have hlog : (0:ℝ) ≤ Real.log (x5:ℝ) := Real.log_nonneg hx1
  have hmin : ((Min.min (x5 + (10000:ℕ)) ((10:ℕ)^(12:ℕ)) : ℕ) : ℝ) ≤ (x5:ℝ) + 10000 := by
    have h := min_le_left (x5 + 10000) (10^12) (α := ℕ)
    exact_mod_cast h
  have hdiv : ((Min.min (x5 + (10000:ℕ)) ((10:ℕ)^(12:ℕ)) : ℕ) : ℝ) / (x3.totient:ℝ) ≤ ((x5:ℝ) + 10000) / (x3.totient:ℝ) :=
    div_le_div_of_nonneg_right hmin (le_of_lt hphi)
  have h10000 : (10000:ℝ) / (x3.totient:ℝ) ≤ 10000 := by
    rw [div_le_iff₀ hphi]
    nlinarith [hphi1]
  have hrel : ((x5:ℝ) + 10000) / (x3.totient:ℝ) = (x5:ℝ) / (x3.totient:ℝ) + (10000:ℝ) / (x3.totient:ℝ) := by
    ring
  have key : ((Min.min (x5 + (10000:ℕ)) ((10:ℕ)^(12:ℕ)) : ℕ) : ℝ) / (x3.totient:ℝ) - (4 * √(x5:ℝ) + Real.log (x5:ℝ)) ≤ (x5:ℝ) / (x3.totient:ℝ) - 1.745 * √(x5:ℝ) := by
    rw [hrel] at hdiv
    nlinarith [hdiv, h10000, hsqrt, hlog]
  have hpsi : (x5:ℝ) / (x3.totient:ℝ) - 1.745 * √(x5:ℝ) ≤
      ∑ x ∈ Finset.range (x5 + (1:ℕ)) with x % x3 = x4 % x3, ArithmeticFunction.vonMangoldt x := by
    linarith [h'.1]
  exact le_trans key hpsi
