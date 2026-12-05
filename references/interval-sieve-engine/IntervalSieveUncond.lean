/-
  R4: unconditional interval remainder bound for the M1 interval sieve.

  `IntervalSieve.lean` reduces the interval Selberg bound to `IntervalRemBound`:
  for every `d > 0`, the count of multiples of `d` in `(A, A+h]` differs from
  `h/d` by at most one.  Here we prove it.
-/
import IntervalSieve

open scoped BigOperators
open Finset

namespace SievePortM1

noncomputable section

/-- `#(Ioc a b) = b - a` for natural numbers. -/
lemma card_Ioc_nat {a b : ℕ} (h : a ≤ b) : (Finset.Ioc a b).card = b - a := by
  have himg : Finset.Ioc a b = (Finset.range (b - a)).image (fun k => a + 1 + k) := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨n - a - 1, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      omega
  rw [himg, Finset.card_image_of_injective _ (fun x y hxy => by omega), Finset.card_range]

/-- The multiples of `d` in `(A, A+h]`: count `= (A+h)/d - A/d`. -/
lemma interval_multiple_card {A h d : ℕ} (hd : 0 < d) :
    ((Finset.Ioc A (A + h)).filter (fun n => d ∣ n)).card = (A + h) / d - A / d := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hstep : A + (h + 1) = (A + h) + 1 := by omega
    rw [hstep]
    have hAI : Finset.Ioc A ((A + h) + 1) = insert ((A + h) + 1) (Finset.Ioc A (A + h)) := by
      ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot : (A + h) + 1 ∉ Finset.Ioc A (A + h) := by simp [Finset.mem_Ioc]
    have hyx : A / d ≤ (A + h) / d := Nat.div_le_div_right (by omega)
    rw [hAI, Finset.filter_insert]
    by_cases hdvd : d ∣ (A + h) + 1
    · rw [if_pos hdvd, Finset.card_insert_of_notMem (by simp [hnot]), ih,
        Nat.succ_div_of_dvd hdvd]
      omega
    · rw [if_neg hdvd, ih, Nat.succ_div_of_not_dvd hdvd]
      try omega

/-- Floor comparison for real division: `m/d < ⌊m/d⌋ + 1`. -/
lemma div_lt_cast_div_add_one (m d : ℕ) (hd : 0 < d) :
    (m : ℝ) / (d : ℝ) < ((m / d : ℕ) : ℝ) + 1 := by
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hmain : (m : ℝ) = (d : ℝ) * ((m / d : ℕ) : ℝ) + ((m % d : ℕ) : ℝ) := by
    have h := Nat.div_add_mod m d
    exact_mod_cast h.symm
  have hmod : ((m % d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast Nat.mod_lt m hd
  have h1 : (m : ℝ) < (((m / d : ℕ) : ℝ) + 1) * (d : ℝ) := by nlinarith
  rw [div_lt_iff₀ hd']
  exact h1

/-- The interval remainder estimate: `|#(d 的倍数) - h/d| ≤ 1`. -/
lemma interval_rem_le_one {A h P : ℕ} (hP : Squarefree P) {d : ℕ} (hd : 0 < d) :
    |(intervalSieve A h P hP).rem d| ≤ 1 := by
  have hcnt : ((Finset.Ioc A (A + h)).filter (fun n => d ∣ n)).card
      = (A + h) / d - A / d := interval_multiple_card hd
  have hmult : ((∑ n ∈ (intervalSieve A h P hP).support, if d ∣ n then (1 : ℝ) else 0))
      = (((A + h) / d - A / d : ℕ) : ℝ) := by
    show ((∑ n ∈ Finset.Ioc A (A + h), if d ∣ n then (1 : ℝ) else 0))
      = (((A + h) / d - A / d : ℕ) : ℝ)
    rw [← hcnt, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    rw [Finset.sum_filter]
  have hnu : ((intervalSieve A h P hP).nu d) * (intervalSieve A h P hP).totalMass
      = (h : ℝ) / (d : ℝ) := by
    show (((d : ℝ))⁻¹) * (h : ℝ) = (h : ℝ) / (d : ℝ)
    rw [div_eq_mul_inv]; ring
  have hrem : (intervalSieve A h P hP).rem d
      = (((A + h) / d - A / d : ℕ) : ℝ) - (h : ℝ) / (d : ℝ) := by
    show ((∑ n ∈ (intervalSieve A h P hP).support, if d ∣ n then (1 : ℝ) else 0))
        - ((intervalSieve A h P hP).nu d) * (intervalSieve A h P hP).totalMass = _
    rw [hmult, hnu]
  rw [hrem]
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hcast : (((A + h) / d - A / d : ℕ) : ℝ)
      = (((A + h) / d : ℕ) : ℝ) - ((A / d : ℕ) : ℝ) := by
    rw [Nat.cast_sub (Nat.div_le_div_right (by omega))]
  have hupper : (((A + h) / d - A / d : ℕ) : ℝ) ≤ (h : ℝ) / (d : ℝ) + 1 := by
    have h1 : (((A + h) / d : ℕ) : ℝ) ≤ ((A : ℝ) + h) / (d : ℝ) := by
      have h := Nat.cast_div_le (α := ℝ) (m := A + h) (n := d)
      push_cast at h; exact h
    have h2 : ((A : ℝ) / (d : ℝ)) - 1 < ((A / d : ℕ) : ℝ) := by
      have := div_lt_cast_div_add_one A d hd; linarith
    have h3 : ((A : ℝ) + h) / (d : ℝ) = (A : ℝ) / (d : ℝ) + (h : ℝ) / (d : ℝ) := by
      rw [add_div]
    rw [hcast]; linarith
  have hlower : ((h : ℝ) / (d : ℝ) - 1 : ℝ) ≤ (((A + h) / d - A / d : ℕ) : ℝ) := by
    have hx_le : ((A / d : ℕ) : ℝ) ≤ (A : ℝ) / (d : ℝ) := Nat.cast_div_le
    have hy_gt : ((A : ℝ) + h) / (d : ℝ) < (((A + h) / d : ℕ) : ℝ) + 1 := by
      have h := div_lt_cast_div_add_one (A + h) d hd
      push_cast at h
      exact h
    have h3 : ((A : ℝ) + h) / (d : ℝ) = (A : ℝ) / (d : ℝ) + (h : ℝ) / (d : ℝ) := by
      rw [add_div]
    rw [hcast]; linarith
  rw [abs_le]; constructor <;> linarith

/-- **Unconditional explicit interval sieve bound.** -/
theorem interval_rough_bound_uncond (A h : ℕ) (P : ℕ) (hP : Squarefree P)
    (z : ℕ) (hz : 1 ≤ z) :
    (intervalSieve A h P hP).siftedSum ≤
      (h : ℝ) /
        Conjectures.TwinPrimes.CofactorTwoLinearSieve_aux.OAI.Problem337.SelbergOptimal.normalizer
          (intervalSieve A h P hP) z
        + (z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ 4 :=
  interval_rough_bound A h P hP z hz (fun d hd => interval_rem_le_one hP hd)

end

end SievePortM1
