/-
  CentralGainHardness.lean

  Purpose: show that the frozen task `L-legendre-circle-central-gain`
  ("signed central-arc gain at least 3n/2") together with the *already verified*
  module `Conjectures.Legendre.CirclePeripheralLoss` implies the parent Legendre
  endpoint statement (a prime in every interval (n^2, (n+1)^2) for all large n).

  Consequence: a proof of the central-gain task would prove Legendre's conjecture.
  Hence the task is at least as hard as the parent conjecture; it cannot be
  obtained by a direction-reversing reuse of the peripheral-loss machinery.

  The file is self-contained apart from `CirclePeripheralLoss` (the verified
  module) and Mathlib.
-/
import Mathlib
import CirclePeripheralLoss

open MeasureTheory Set Filter
open scoped Interval Topology BigOperators

namespace LegendreCircleHardness

/-! ## The Fejér kernel and its integral, copied from the verified module -/

noncomputable def s (t : ℝ) : ℝ :=
  2 * ∫ u in (0 : ℝ)..1, Real.cos (2 * Real.pi * t * u)

theorem s_zero : s 0 = 2 := by
  norm_num [s]

theorem s_eq_sin_div {t : ℝ} (ht : t ≠ 0) :
    s t = Real.sin (2 * Real.pi * t) / (Real.pi * t) := by
  rw [s, intervalIntegral.integral_comp_mul_left Real.cos
    (show 2 * Real.pi * t ≠ 0 by positivity), mul_zero, mul_one, integral_cos]
  simp [Real.sin_zero]
  field_simp

private theorem continuous_integrable {f : ℝ → ℝ} {a b : ℝ} (h : Continuous f) :
    IntervalIntegrable f volume a b := h.intervalIntegrable _ _

/-! ## The exact objects of the frozen statement -/

/-- The square window `(n^2, n^2 + 2n] = (n^2, (n+1)^2 - 1]`. -/
def squareWindow (n : ℕ) : Finset ℕ := Finset.Ioc (n ^ 2) (n ^ 2 + 2 * n)

/-- The prime-log weight of the frozen statement. -/
noncomputable def circleWeight (m : ℕ) : ℝ :=
  if m.Prime then Real.log (m : ℝ) else 0

/-- The frozen `F`. -/
noncomputable def F (n : ℕ) (t : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 (2 * n ^ 2),
    (circleWeight m : ℂ) * Complex.exp (((2 * Real.pi * (m : ℝ) * t : ℝ) : ℂ) * Complex.I)

/-- The frozen `D`. -/
noncomputable def D (n : ℕ) (t : ℝ) : ℂ :=
  ∑ m ∈ squareWindow n,
    Complex.exp (((-2 * Real.pi * (m : ℝ) * t : ℝ) : ℂ) * Complex.I)

/-- The frozen `f = Re (F * D)`. -/
noncomputable def f (n : ℕ) (t : ℝ) : ℝ := (F n t * D n t).re

/-! ## Fourier expansion and orthogonality -/

private theorem f_eq (n : ℕ) (t : ℝ) :
    f n t =
      ∑ m ∈ Finset.Icc 1 (2 * n ^ 2), ∑ j ∈ squareWindow n,
        circleWeight m * Real.cos (2 * Real.pi * ((m : ℝ) - (j : ℝ)) * t) := by
  unfold f F D
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
    Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  congr 2
  ring

private theorem f_continuous (n : ℕ) : Continuous (f n) := by
  simp only [funext (f_eq n)]
  fun_prop

private theorem integral_f (n : ℕ) (a b : ℝ) :
    (∫ t in a..b, f n t) =
      ∑ m ∈ Finset.Icc 1 (2 * n ^ 2), circleWeight m *
        ∑ j ∈ squareWindow n, ∫ t in a..b,
          Real.cos (2 * Real.pi * ((m : ℝ) - (j : ℝ)) * t) := by
  simp only [f_eq]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [intervalIntegral.integral_finsetSum, Finset.mul_sum]
    · exact Finset.sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _
    · intro j _
      exact continuous_integrable (by fun_prop)
  · intro m _
    exact continuous_integrable (by fun_prop)

private theorem integral_cos_symmetric (k a : ℝ) :
    (∫ t in (-a)..a, Real.cos (2 * Real.pi * k * t)) = a * s (k * a) := by
  rcases eq_or_ne (2 * Real.pi * k) 0 with hk | hk
  · have hk' : k = 0 := by
      rcases mul_eq_zero.mp hk with h | h
      · exact False.elim ((show 2 * Real.pi ≠ 0 by positivity) h)
      · exact h
    simp [hk', s_zero]
    ring
  · have hleft := intervalIntegral.integral_comp_mul_left Real.cos (a := -a) (b := a) hk
    have hangle : 2 * Real.pi * (k * a) = (2 * Real.pi * k) * a := by ring
    by_cases ha : a = 0
    · simp [ha]
    have hka : k * a ≠ 0 := mul_ne_zero (fun h => hk (by simp [h])) ha
    rw [hleft, integral_cos, mul_neg, Real.sin_neg, s_eq_sin_div hka, hangle, smul_eq_mul]
    field_simp
    ring

private theorem integral_cos_orthogonal (m j : ℕ) :
    (∫ t in (-1/2 : ℝ)..(1/2 : ℝ),
      Real.cos (2 * Real.pi * ((m : ℝ) - (j : ℝ)) * t)) =
        if m = j then 1 else 0 := by
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num]
  rw [integral_cos_symmetric]
  split_ifs with hm
  · norm_num [hm, s_zero]
  · have h : (m : ℝ) - (j : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hm)
    rw [s_eq_sin_div (mul_ne_zero h (by norm_num))]
    have heq : 2 * Real.pi * (((m : ℝ) - (j : ℝ)) * (1 / 2)) =
        (((m : ℤ) - (j : ℤ) : ℤ) : ℝ) * Real.pi := by push_cast; ring
    rw [heq, Real.sin_int_mul_pi, zero_div, mul_zero]

private theorem squareWindow_subset {n : ℕ} (hn : 3 ≤ n) :
    squareWindow n ⊆ Finset.Icc 1 (2 * n ^ 2) := by
  intro m hm
  have hm' := Finset.mem_Ioc.mp hm
  have hb : n ^ 2 + 2 * n ≤ 2 * n ^ 2 := by nlinarith
  exact Finset.mem_Icc.mpr ⟨by omega, hm'.2.trans hb⟩

/-- Orthogonality: the integral of `f` over a full period is the prime log-mass of
the square window. -/
theorem integral_f_full {n : ℕ} (hn : 3 ≤ n) :
    (∫ t in (-1/2 : ℝ)..(1/2 : ℝ), f n t) =
      ∑ m ∈ squareWindow n, circleWeight m := by
  rw [integral_f]
  simp only [integral_cos_orthogonal]
  simp only [Finset.sum_ite_eq, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  congr 1
  ext m
  simp only [Finset.mem_filter]
  exact ⟨And.right, fun hm => ⟨squareWindow_subset hn hm, hm⟩⟩

/-! ## Main hardness theorem -/

/-- Legendre's endpoint statement, in square-window form. -/
def HasPrime (n : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

/-- The central-gain task, in our notation. -/
def CentralGain : Prop :=
  ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N, (3 / 2 : ℝ) * (n : ℝ) ≤
    ∫ t in -(1 / (n : ℝ))..(1 / (n : ℝ)), f n t

/-- The (verified) peripheral-loss statement, in our notation. -/
def PeripheralLoss : Prop :=
  ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N, -(n : ℝ) ≤
    (∫ t in (-1/2 : ℝ)..(-(1 / (n : ℝ))), f n t) +
      (∫ t in (1 / (n : ℝ))..(1/2 : ℝ), f n t)

/-- The peripheral-loss statement is exactly the verified module's theorem. -/
theorem peripheralLoss_verified : PeripheralLoss := by
  simpa only [PeripheralLoss, f, F, D, circleWeight, squareWindow] using
    Conjectures.Legendre.CirclePeripheralLoss

/-- Central gain plus peripheral loss forces positive prime log-mass in the
window, hence a prime there. -/
theorem window_mass_of_central_gain
    (hC : CentralGain) : ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N, (1 / 2 : ℝ) * (n : ℝ) ≤
      ∑ m ∈ squareWindow n, circleWeight m := by
  obtain ⟨Nc, hNc, hc⟩ := hC
  obtain ⟨Np, hNp, hp⟩ := peripheralLoss_verified
  refine ⟨max Nc Np, le_trans hNc (le_max_left _ _), ?_⟩
  intro n hn
  have hnc : Nc ≤ n := le_trans (le_max_left _ _) hn
  have hnp : Np ≤ n := le_trans (le_max_right _ _) hn
  have hn3 : 3 ≤ n := le_trans hNc hnc
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hi : IntervalIntegrable (f n) volume (-1/2) (1/2) :=
    (f_continuous n).intervalIntegrable _ _
  have hi1 : IntervalIntegrable (f n) volume (-1/2) (-(1 / (n : ℝ))) :=
    (f_continuous n).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (f n) volume (-(1 / (n : ℝ))) (1 / (n : ℝ)) :=
    (f_continuous n).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (f n) volume (1 / (n : ℝ)) (1 / 2) :=
    (f_continuous n).intervalIntegrable _ _
  have hi12 : IntervalIntegrable (f n) volume (-1/2) (1 / (n : ℝ)) :=
    (f_continuous n).intervalIntegrable _ _
  have hsplit1 :
      (∫ t in (-1/2 : ℝ)..(-(1 / (n : ℝ))), f n t) +
        (∫ t in (-(1 / (n : ℝ)))..(1 / (n : ℝ)), f n t) =
      ∫ t in (-1/2 : ℝ)..(1 / (n : ℝ)), f n t :=
    intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have hsplit2 :
      (∫ t in (-1/2 : ℝ)..(1 / (n : ℝ)), f n t) +
        (∫ t in (1 / (n : ℝ))..(1/2 : ℝ), f n t) =
      ∫ t in (-1/2 : ℝ)..(1/2 : ℝ), f n t :=
    intervalIntegral.integral_add_adjacent_intervals hi12 hi3
  have hfull := integral_f_full hn3
  have hcen : (3 / 2 : ℝ) * (n : ℝ) ≤ ∫ t in (-(1 / (n : ℝ)))..(1 / (n : ℝ)), f n t :=
    hc n hnc
  have hper := hp n hnp
  linarith only [hsplit1, hsplit2, hfull, hcen, hper, hnpos]

/-- **If the central-gain task is proved, then Legendre's conjecture holds for all
sufficiently large `n`.**  (The peripheral-loss input is the already verified
module `Conjectures.Legendre.CirclePeripheralLoss`.) -/
theorem central_gain_implies_endpoint (hC : CentralGain) :
    ∃ N : ℕ, ∀ n ≥ N, HasPrime n := by
  obtain ⟨N, hN, hmass⟩ := window_mass_of_central_gain hC
  refine ⟨N, ?_⟩
  intro n hn
  have hn3 : 3 ≤ n := le_trans hN hn
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) * (n : ℝ) := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    linarith
  have hsum : 0 < ∑ m ∈ squareWindow n, circleWeight m := lt_of_lt_of_le hpos (hmass n hn)
  by_contra hno
  have hno' : ∀ p : ℕ, p.Prime → ¬ (n ^ 2 < p ∧ p < (n + 1) ^ 2) := by
    intro p hp hpp
    exact hno ⟨p, hp, hpp.1, hpp.2⟩
  have hzero : ∑ m ∈ squareWindow n, circleWeight m = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    have hm' := Finset.mem_Ioc.mp hm
    have hmp : ¬ m.Prime := by
      intro hp
      exact hno' m hp ⟨hm'.1, lt_of_le_of_lt hm'.2 (by nlinarith)⟩
    simp [circleWeight, hmp]
  linarith

end LegendreCircleHardness
