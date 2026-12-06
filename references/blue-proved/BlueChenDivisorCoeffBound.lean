import Mathlib

open Finset

/-- Coefficient bound for the Chen divisor expansion: away from the rough part the divisor sum
has at most `K` terms, each of coefficient at most one. -/
theorem Conjectures.Goldbach.BlueChenDivisorCoeffBound :
    ∀ d z₀ z₁ K : ℕ, 0 < d → 2 ≤ z₀ → z₀ ≤ z₁ → d < z₀^(K+1) →
    ∀ a : ℕ → ℝ, ∀ b : ℕ → ℕ → ℝ, (∀ e, |a e| ≤ 1) → (∀ q e, |b q e| ≤ 1) →
    |a d - (1/2:ℝ)*∑ q ∈ d.primeFactors.filter (fun q => z₀ ≤ q ∧ q < z₁),
      b q (d/q)| ≤ 1 + (K:ℝ)/2 := by
  intro d z₀ z₁ K hd h2 hz hlt a b ha hb
  classical
  set T := d.primeFactors.filter (fun q => z₀ ≤ q ∧ q < z₁) with hTdef
  have hTsub : T ⊆ d.primeFactors := Finset.filter_subset _ _
  have hprime : ∀ q ∈ T, q.Prime :=
    fun q hq => Nat.prime_of_mem_primeFactors (hTsub hq)
  have hge2 : ∀ q ∈ T, z₀ ≤ q := fun q hq => (Finset.mem_filter.mp hq).2.1
  -- The product of the primes in `T` divides `d`.
  have hdvd : (∏ q ∈ T, q) ∣ d := by
    have hfactor : ∏ q ∈ d.primeFactors, q ^ d.factorization q = d := by
      have h := Nat.prod_factorization_pow_eq_self hd.ne'
      simpa only [Finsupp.prod, Nat.support_factorization] using h
    have hprod_subset : (∏ q ∈ T, q)
        = ∏ q ∈ d.primeFactors, (if q ∈ T then q else 1) := by
      calc ∏ q ∈ T, q = ∏ q ∈ T, (if q ∈ T then q else 1) := by
            refine Finset.prod_congr rfl ?_
            intro q hq
            simp [hq]
        _ = ∏ q ∈ d.primeFactors, (if q ∈ T then q else 1) :=
            Finset.prod_subset hTsub (by intro x _ hx; simp [hx])
    rw [← hfactor, hprod_subset]
    refine Finset.prod_dvd_prod_of_dvd _ _ ?_
    intro q hq
    by_cases hqT : q ∈ T
    · rw [if_pos hqT]
      exact dvd_pow_self q
        ((hprime q hqT).factorization_pos_of_dvd hd.ne'
          (Nat.dvd_of_mem_primeFactors hq)).ne'
    · rw [if_neg hqT]
      exact one_dvd _
  -- Hence there are at most `K` of them.
  have hcard : T.card ≤ K := by
    have hge : z₀ ^ T.card ≤ ∏ q ∈ T, q := by
      calc z₀ ^ T.card = ∏ q ∈ T, z₀ := by rw [Finset.prod_const]
        _ ≤ ∏ q ∈ T, q := Finset.prod_le_prod (fun q hq => hge2 q hq)
    have hle : z₀ ^ T.card ≤ d := le_trans hge (Nat.le_of_dvd hd hdvd)
    have hlt' : z₀ ^ T.card < z₀ ^ (K + 1) := lt_of_le_of_lt hle hlt
    have hK := (Nat.pow_lt_pow_iff_right (by omega : 1 < z₀)).mp hlt'
    omega
  -- The band sum is at most the number of its terms.
  have hsum_bound : |∑ q ∈ T, b q (d / q)| ≤ (T.card : ℝ) := by
    calc |∑ q ∈ T, b q (d / q)| ≤ ∑ q ∈ T, |b q (d / q)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ T, (1 : ℝ) := by
          refine Finset.sum_le_sum ?_
          intro q _
          exact hb q (d / q)
      _ = (T.card : ℝ) := by simp
  have hTcard : (T.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hcard
  calc |a d - (1/2:ℝ) * ∑ q ∈ T, b q (d / q)|
      ≤ |a d| + |(1/2:ℝ) * ∑ q ∈ T, b q (d / q)| := abs_sub _ _
    _ = |a d| + (1/2) * |∑ q ∈ T, b q (d / q)| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    _ ≤ 1 + (K:ℝ)/2 := by
        have h1 := ha d
        nlinarith [hsum_bound, hTcard]
