import Mathlib

open Finset

/-- Reindexing lemma: for a prime `q` dividing `m`, summing over the divisors of `m / q`
is the same as summing over the divisors of `m` that are multiples of `q`, divided by `q`. -/
private lemma sum_divisors_div_eq {m q : ℕ} (hm : 0 < m) (hq : q.Prime) (hqm : q ∣ m)
    (b : ℕ → ℕ → ℝ) :
    ∑ d ∈ (m / q).divisors, b q d
      = ∑ e ∈ m.divisors.filter (fun e => q ∣ e), b q (e / q) := by
  have hq0 : 0 < q := hq.pos
  have hm1 : q * (m / q) = m := Nat.mul_div_cancel' hqm
  refine Finset.sum_bij (fun d _ => q * d) ?_ ?_ ?_ ?_
  · intro d hd
    rw [Nat.mem_divisors] at hd
    rw [Finset.mem_filter, Nat.mem_divisors]
    obtain ⟨hdvd, -⟩ := hd
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨⟨⟨k, ?_⟩, hm.ne'⟩, ⟨d, rfl⟩⟩
    rw [← hm1, hk]
    ring
  · intro a _ c _ hac
    exact Nat.mul_left_cancel hq0 hac
  · intro e he
    rw [Finset.mem_filter, Nat.mem_divisors] at he
    obtain ⟨⟨hedvd, -⟩, hqe⟩ := he
    refine ⟨e / q, ?_, Nat.mul_div_cancel' hqe⟩
    rw [Nat.mem_divisors]
    refine ⟨?_, ?_⟩
    · obtain ⟨k, hk⟩ := hedvd
      refine ⟨k, ?_⟩
      have he1 : q * (e / q) = e := Nat.mul_div_cancel' hqe
      apply Nat.mul_left_cancel hq0
      calc q * (m / q) = m := hm1
        _ = e * k := hk
        _ = q * (e / q) * k := by rw [he1]
        _ = q * ((e / q) * k) := by ring
    · exact (Nat.div_pos (Nat.le_of_dvd hm hqm) hq0).ne'
  · intro d _
    show b q d = b q ((q * d) / q)
    rw [Nat.mul_div_cancel_left d hq0]

/-- Main reindexing identity: the "outer" Chen sum over prime band elements dividing `m`,
expanded over divisors of `m / q`, equals the "inner" sum over divisors of `m`. -/
private lemma chen_double_sum_eq {m z₀ z₁ : ℕ} (hm : 0 < m)
    (b : ℕ → ℕ → ℝ) :
    ∑ q ∈ (Finset.Ico z₀ z₁).filter Nat.Prime |>.filter (fun q => q ∣ m),
        ∑ d ∈ (m / q).divisors, b q d
      = ∑ d ∈ m.divisors,
          ∑ q ∈ (Finset.Ico z₀ z₁).filter Nat.Prime |>.filter (fun q => q ∣ d),
            b q (d / q) := by
  classical
  calc ∑ q ∈ ((Finset.Ico z₀ z₁).filter Nat.Prime).filter (fun q => q ∣ m),
          ∑ d ∈ (m / q).divisors, b q d
      = ∑ q ∈ (Finset.Ico z₀ z₁).filter Nat.Prime,
          if q ∣ m then ∑ d ∈ (m / q).divisors, b q d else 0 := by
        rw [Finset.sum_filter]
    _ = ∑ q ∈ (Finset.Ico z₀ z₁).filter Nat.Prime,
          ∑ e ∈ m.divisors, if q ∣ e then b q (e / q) else 0 := by
        refine Finset.sum_congr rfl ?_
        intro q hq
        have hq' : q.Prime := (Finset.mem_filter.mp hq).2
        by_cases hqm : q ∣ m
        · rw [if_pos hqm, ← Finset.sum_filter]
          exact sum_divisors_div_eq hm hq' hqm b
        · rw [if_neg hqm]
          symm
          apply Finset.sum_eq_zero
          intro e he
          rw [Nat.mem_divisors] at he
          have hqe : ¬ q ∣ e := fun h => hqm (h.trans he.1)
          simp [hqe]
    _ = ∑ e ∈ m.divisors,
          ∑ q ∈ (Finset.Ico z₀ z₁).filter Nat.Prime,
            if q ∣ e then b q (e / q) else 0 := Finset.sum_comm
    _ = ∑ d ∈ m.divisors,
          ∑ q ∈ ((Finset.Ico z₀ z₁).filter Nat.Prime).filter (fun q => q ∣ d),
            b q (d / q) := by
        refine Finset.sum_congr rfl ?_
        intro d _
        simp only [Finset.sum_filter]

theorem Conjectures.Goldbach.ChenDivisorExpansion :
    ∀ m z₀ z₁ : ℕ, 0 < m → 2 ≤ z₀ → z₀ ≤ z₁ →
    ∀ a : ℕ → ℝ, ∀ b : ℕ → ℕ → ℝ,
    let band := (Finset.Ico z₀ z₁).filter Nat.Prime
    let W := (∑ d ∈ m.divisors, a d) -
      (1/2:ℝ)*∑ q ∈ band.filter (fun q => q ∣ m), ∑ d ∈ (m/q).divisors, b q d
    W = ∑ d ∈ m.divisors,
      (a d - (1/2:ℝ)*∑ q ∈ band.filter (fun q => q ∣ d), b q (d/q)) := by
  intro m z₀ z₁ hm hz hzz a b
  dsimp only
  have hmain := chen_double_sum_eq (z₀ := z₀) (z₁ := z₁) hm b
  rw [hmain, Finset.sum_sub_distrib, Finset.mul_sum]

