import Mathlib

-- ===== ChenDivisorExpansion =====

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


-- ===== RedAChenWeightTotalVariation =====

/-- Total-variation bound for the Chen lower-bound weight: if `C ⊆ S` and every weight is at most
`1` on `C` and at most `0` outside `C`, then the `ℓ¹` norm on `S` is at most
`2 * |C| - ∑ W`. -/
theorem Conjectures.Goldbach.RedAChenWeightTotalVariation :
    ∀ S C : Finset ℕ, C ⊆ S → ∀ W : ℕ → ℝ,
      (∀ p ∈ S, W p ≤ if p ∈ C then (1:ℝ) else 0) →
      ∑ p ∈ S, |W p| ≤ 2*(C.card:ℝ) - ∑ p ∈ S, W p := by
  intro S C hCS W hW
  have key : ∑ p ∈ S, (|W p| + W p) ≤ 2 * (C.card : ℝ) := by
    calc ∑ p ∈ S, (|W p| + W p)
        ≤ ∑ p ∈ S, 2 * (if p ∈ C then (1:ℝ) else 0) := by
          refine Finset.sum_le_sum ?_
          intro p hp
          have h := hW p hp
          by_cases hpc : p ∈ C
          · rw [if_pos hpc] at h ⊢
            rcases le_or_gt 0 (W p) with h0 | h0
            · rw [abs_of_nonneg h0]; linarith
            · rw [abs_of_neg h0]; linarith
          · rw [if_neg hpc] at h ⊢
            have h' : W p ≤ 0 := h
            rcases le_or_gt 0 (W p) with h0 | h0
            · have hz : W p = 0 := le_antisymm h' h0
              simp [hz]
            · rw [abs_of_neg h0]; linarith
      _ = 2 * ∑ p ∈ S, (if p ∈ C then (1:ℝ) else 0) := by rw [Finset.mul_sum]
      _ = 2 * (C.card : ℝ) := by
          have hf : S.filter (fun p => p ∈ C) = C := by
            ext x
            simp only [Finset.mem_filter]
            exact ⟨fun h => h.2, fun h => ⟨hCS h, h⟩⟩
          rw [Finset.sum_boole, hf]
  have hsplit : ∑ p ∈ S, (|W p| + W p) = ∑ p ∈ S, |W p| + ∑ p ∈ S, W p :=
    Finset.sum_add_distrib
  linarith

-- ===== BlueChenDivisorCoeffBound =====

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

-- ===== BlueChenSignedFiniteBridge =====

open scoped Classical

set_option maxHeartbeats 2000000

open Finset

namespace BlueBridge

/-- `rough z m`: `m` is nonzero and every prime factor of `m` is at least `z`. -/
def rough (z m : ℕ) : Prop :=
  m ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ m → z ≤ p

/-- The `[z₀, z₁)` prime band. -/
def band (z₀ z₁ m : ℕ) : Finset ℕ :=
  m.primeFactors.filter (fun q => z₀ ≤ q ∧ q < z₁)

/-- Three almost-prime shape. -/
def p3 (z₀ z₁ m : ℕ) : Prop :=
  rough z₀ m ∧ ArithmeticFunction.cardFactors m = 3 ∧ (band z₀ z₁ m).card = 1 ∧
    ∀ q ∈ band z₀ z₁ m, ¬ q ^ 2 ∣ m

/-- Squareful shape. -/
def sq (z₀ z₁ m : ℕ) : Prop :=
  rough z₀ m ∧ ∃ q : ℕ, q.Prime ∧ z₀ ≤ q ∧ q < z₁ ∧ q ^ 2 ∣ m

/-- Prime factorization product, phrased as a `Finset` product over `primeFactors`. -/
lemma prod_factorization {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  have h := Nat.prod_factorization_pow_eq_self hn
  simpa only [Finsupp.prod, Nat.support_factorization] using h

/-- A list all of whose entries are at least `z` has product at least `z ^ length`. -/
lemma le_prod_of_forall_le {l : List ℕ} {z : ℕ} (h : ∀ a ∈ l, z ≤ a) :
    z ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
      have ha : z ≤ a := h a (by simp)
      have ht : z ^ t.length ≤ t.prod := ih (fun b hb => h b (by simp [hb]))
      simp only [List.length_cons, List.prod_cons]
      calc z ^ (t.length + 1) = z ^ t.length * z := by rw [pow_succ]
        _ ≤ t.prod * a := Nat.mul_le_mul ht ha
        _ = a * t.prod := Nat.mul_comm _ _

/-- If `q` is a band prime of `m`, then `rough z m` passes to `m / q`. -/
lemma rough_div {z z₁ m q : ℕ} (hr : rough z m) (hq : q ∈ band z z₁ m) :
    rough z (m / q) := by
  have hmem : q ∈ m.primeFactors := (Finset.mem_filter.mp hq).1
  have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hmem
  have hqdvd : q ∣ m := Nat.dvd_of_mem_primeFactors hmem
  have hm0 : m ≠ 0 := hr.1
  have hqle : q ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hqdvd
  refine ⟨?_, ?_⟩
  · exact (Nat.div_pos hqle hqprime.pos).ne'
  · intro r hrp hrdvd
    exact hr.2 r hrp (hrdvd.trans (Nat.div_dvd_of_dvd hqdvd))

/-- If no band prime exists, all prime factors are at least `z₁`, hence
`z₁ ^ Ω n ≤ n`. -/
lemma band_zero_pow_le {z z₁ n : ℕ} (hr : rough z n)
    (hb : (band z z₁ n).card = 0) :
    z₁ ^ ArithmeticFunction.cardFactors n ≤ n := by
  have hn0 : n ≠ 0 := hr.1
  have hprod := prod_factorization hn0
  have hle : ∏ p ∈ n.primeFactors, z₁ ^ n.factorization p
      ≤ ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
    refine Finset.prod_le_prod ?_
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hz : z ≤ p := hr.2 p hpp (Nat.dvd_of_mem_primeFactors hp)
    have hz1p : z₁ ≤ p := by
      by_contra hlt
      have hplt : p < z₁ := by omega
      have hmem : p ∈ band z z₁ n := by
        simp only [band, Finset.mem_filter]
        exact ⟨hp, hz, hplt⟩
      have hpos : 0 < (band z z₁ n).card := Finset.card_pos.mpr ⟨p, hmem⟩
      omega
    exact Nat.pow_le_pow_left hz1p _
  calc z₁ ^ ArithmeticFunction.cardFactors n
      = z₁ ^ ∑ p ∈ n.primeFactors, n.factorization p := by
        rw [ArithmeticFunction.cardFactors_eq_sum_factorization]
        simp only [Finsupp.sum, Nat.support_factorization]
    _ = ∏ p ∈ n.primeFactors, z₁ ^ n.factorization p := by
        rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ ∏ p ∈ n.primeFactors, p ^ n.factorization p := hle
    _ = n := hprod

/-- If the band is the singleton `{q}` and `q ^ 2 ∤ n`, then every other prime factor is
at least `z₁`, giving `z * z₁ ^ (Ω n - 1) ≤ n`. -/
lemma band_one_pow_le {z z₁ n q : ℕ} (hr : rough z n)
    (hq : q ∈ band z z₁ n) (hcard : (band z z₁ n).card = 1)
    (hnosq : ¬ q ^ 2 ∣ n) :
    z * z₁ ^ (ArithmeticFunction.cardFactors n - 1) ≤ n := by
  have hn0 : n ≠ 0 := hr.1
  have hqmem : q ∈ n.primeFactors := (Finset.mem_filter.mp hq).1
  have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hqmem
  have hqdvd : q ∣ n := Nat.dvd_of_mem_primeFactors hqmem
  have hzq : z ≤ q := hr.2 q hqprime hqdvd
  have he1 : n.factorization q = 1 := by
    have h1 : 1 ≤ n.factorization q :=
      (Nat.Prime.dvd_iff_one_le_factorization hqprime hn0).mp hqdvd
    have h2 : ¬ 2 ≤ n.factorization q := by
      intro h
      exact hnosq ((hqprime.pow_dvd_iff_le_factorization hn0).mpr h)
    omega
  have hprod := prod_factorization hn0
  have hn_eq : n = q * ∏ p ∈ n.primeFactors \ {q}, p ^ n.factorization p := by
    calc n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := hprod.symm
      _ = q ^ n.factorization q * ∏ p ∈ n.primeFactors \ {q}, p ^ n.factorization p :=
          Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hqmem _
      _ = q * ∏ p ∈ n.primeFactors \ {q}, p ^ n.factorization p := by rw [he1, pow_one]
  have hsum_split : ArithmeticFunction.cardFactors n
      = n.factorization q + ∑ p ∈ n.primeFactors \ {q}, n.factorization p := by
    rw [ArithmeticFunction.cardFactors_eq_sum_factorization]
    simp only [Finsupp.sum, Nat.support_factorization]
    rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem hqmem]
  have hsum : ∑ p ∈ n.primeFactors \ {q}, n.factorization p
      = ArithmeticFunction.cardFactors n - 1 := by omega
  have huniq : band z z₁ n = {q} := by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
    have hqa : q = a := by
      have : q ∈ ({a} : Finset ℕ) := ha ▸ hq
      simpa using this
    rw [hqa, ha]
  have hrest : z₁ ^ (ArithmeticFunction.cardFactors n - 1)
      ≤ ∏ p ∈ n.primeFactors \ {q}, p ^ n.factorization p := by
    rw [← hsum, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod ?_
    intro p hp
    have hpmem : p ∈ n.primeFactors := (Finset.mem_sdiff.mp hp).1
    have hpq : p ≠ q := by
      have h := (Finset.mem_sdiff.mp hp).2
      simpa using h
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    have hzp : z ≤ p := hr.2 p hpp (Nat.dvd_of_mem_primeFactors hpmem)
    have hz1p : z₁ ≤ p := by
      by_contra hlt
      have hplt : p < z₁ := by omega
      have hmem : p ∈ band z z₁ n := by
        simp only [band, Finset.mem_filter]
        exact ⟨hpmem, hzp, hplt⟩
      rw [huniq] at hmem
      exact hpq (by simpa using hmem)
    exact Nat.pow_le_pow_left hz1p _
  calc z * z₁ ^ (ArithmeticFunction.cardFactors n - 1)
      ≤ q * ∏ p ∈ n.primeFactors \ {q}, p ^ n.factorization p :=
        Nat.mul_le_mul hzq hrest
    _ = n := hn_eq.symm

/-- The signed finite Chen bridge (frozen statement). -/
theorem bridge_aux :
    let rough := fun z m : ℕ => m ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ m → z ≤ p
    let band := fun z₀ z₁ m : ℕ => m.primeFactors.filter (fun q => z₀ ≤ q ∧ q < z₁)
    let p3 := fun z₀ z₁ m : ℕ => rough z₀ m ∧ ArithmeticFunction.cardFactors m=3 ∧
      (band z₀ z₁ m).card=1 ∧ ∀ q ∈ band z₀ z₁ m, ¬ q^2 ∣ m
    let sq := fun z₀ z₁ m : ℕ => rough z₀ m ∧ ∃ q : ℕ, q.Prime ∧ z₀ ≤ q ∧ q < z₁ ∧ q^2 ∣ m
    ∀ N z₀ z₁ : ℕ, 2 ≤ z₀ → z₀ ≤ z₁ → N < z₁^3 →
    let P := (Finset.range N).filter Nat.Prime
    ∀ (wm : ℕ → ℝ) (wp : ℕ → ℕ → ℝ),
    (∀ p ∈ P, wm p ≤ if rough z₀ (N-p) then (1:ℝ) else 0) →
    (∀ p ∈ P, ∀ q, (if rough z₀ ((N-p)/q) then (1:ℝ) else 0) ≤ wp p q ∧ 0 ≤ wp p q) →
    let W := fun p => wm p-(1/2:ℝ)*∑ q ∈ band z₀ z₁ (N-p), wp p q
    let M := ∑ p ∈ P, W p
    let L := ∑ p ∈ P, W p*(-1:ℝ)^ArithmeticFunction.cardFactors (N-p)
    let T := ((P.filter (fun p => p3 z₀ z₁ (N-p))).card:ℝ)
    let E := ((P.filter (fun p => sq z₀ z₁ (N-p))).card:ℝ)
    M-L ≤ 2*((P.filter (fun p => (N-p).Prime ∧ z₀ ≤ N-p)).card:ℝ)+T+E := by
  dsimp only
  intro N z₀ z₁ h2 hz hN
  intro wm wp hwm hwp
  let rough : ℕ → ℕ → Prop := fun z m => m ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ m → z ≤ p
  let band : ℕ → ℕ → ℕ → Finset ℕ :=
    fun z₀ z₁ m => m.primeFactors.filter (fun q => z₀ ≤ q ∧ q < z₁)
  let p3 : ℕ → ℕ → ℕ → Prop := fun z₀ z₁ m =>
    (m ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ m → z₀ ≤ p) ∧ ArithmeticFunction.cardFactors m = 3 ∧
      (m.primeFactors.filter (fun q => z₀ ≤ q ∧ q < z₁)).card = 1 ∧
        ∀ q ∈ m.primeFactors.filter (fun q => z₀ ≤ q ∧ q < z₁), ¬ q ^ 2 ∣ m
  let sq : ℕ → ℕ → ℕ → Prop := fun z₀ z₁ m =>
    (m ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ m → z₀ ≤ p) ∧
      ∃ q : ℕ, q.Prime ∧ z₀ ≤ q ∧ q < z₁ ∧ q ^ 2 ∣ m
  let P : Finset ℕ := (Finset.range N).filter Nat.Prime
  let W : ℕ → ℝ := fun p => wm p - (1/2:ℝ) * ∑ q ∈ band z₀ z₁ (N - p), wp p q
  have hwm' : ∀ p ∈ P, wm p ≤ if rough z₀ (N - p) then (1:ℝ) else 0 := hwm
  have hwp' : ∀ p ∈ P, ∀ q : ℕ,
      (if rough z₀ ((N - p) / q) then (1:ℝ) else 0) ≤ wp p q ∧ 0 ≤ wp p q := hwp
  change (∑ p ∈ P, W p) - (∑ p ∈ P, W p * (-1:ℝ) ^ ArithmeticFunction.cardFactors (N - p))
      ≤ 2 * ((P.filter (fun p => (N - p).Prime ∧ z₀ ≤ N - p)).card : ℝ)
        + ((P.filter (fun p => p3 z₀ z₁ (N - p))).card : ℝ)
        + ((P.filter (fun p => sq z₀ z₁ (N - p))).card : ℝ)
  have hpt : ∀ p ∈ P,
      W p * (1 - (-1:ℝ) ^ ArithmeticFunction.cardFactors (N - p)) ≤
        2 * (if (N - p).Prime ∧ z₀ ≤ N - p then (1:ℝ) else 0)
          + (if p3 z₀ z₁ (N - p) then (1:ℝ) else 0)
          + (if sq z₀ z₁ (N - p) then (1:ℝ) else 0) := by
    intro p hp
    have hpN : p < N := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    have hwm_p : wm p ≤ if rough z₀ (N - p) then (1:ℝ) else 0 := hwm' p hp
    have hwp_p : ∀ q : ℕ,
        (if rough z₀ ((N - p) / q) then (1:ℝ) else 0) ≤ wp p q ∧ 0 ≤ wp p q := hwp' p hp
    set n : ℕ := N - p with hn
    have hnpos : 0 < n := by omega
    have hnlt : n < z₁ ^ 3 := by omega
    have hn0 : n ≠ 0 := hnpos.ne'
    have hz1lt : 1 < z₁ := by omega
    have hWp : W p = wm p - (1/2:ℝ) * ∑ q ∈ band z₀ z₁ n, wp p q := rfl
    have hI1 : (0:ℝ) ≤ (if n.Prime ∧ z₀ ≤ n then (1:ℝ) else 0) := by
      split <;> norm_num
    have hI2 : (0:ℝ) ≤ (if p3 z₀ z₁ n then (1:ℝ) else 0) := by
      split <;> norm_num
    have hI3 : (0:ℝ) ≤ (if sq z₀ z₁ n then (1:ℝ) else 0) := by
      split <;> norm_num
    rcases Nat.even_or_odd (ArithmeticFunction.cardFactors n) with hev | hod
    · have hneg : (-1:ℝ) ^ ArithmeticFunction.cardFactors n = 1 := hev.neg_one_pow
      rw [hneg]
      have hfac : (1:ℝ) - 1 = 0 := by norm_num
      rw [hfac, mul_zero]
      have h1 : (0:ℝ) ≤ 2 * (if n.Prime ∧ z₀ ≤ n then (1:ℝ) else 0) := by
        have h0 : (0:ℝ) ≤ (if n.Prime ∧ z₀ ≤ n then (1:ℝ) else 0) := by split <;> norm_num
        linarith
      have h2 : (0:ℝ) ≤ (if p3 z₀ z₁ n then (1:ℝ) else 0) := by split <;> norm_num
      have h3 : (0:ℝ) ≤ (if sq z₀ z₁ n then (1:ℝ) else 0) := by split <;> norm_num
      linarith
    · have hneg : (-1:ℝ) ^ ArithmeticFunction.cardFactors n = -1 := hod.neg_one_pow
      rw [hneg]
      have hfac : (1:ℝ) - (-1) = 2 := by norm_num
      rw [hfac]
      by_cases hr : rough z₀ n
      · have hwmL : wm p ≤ 1 := by
          have h := hwm_p
          simpa [if_pos hr] using h
        have hsumge : ((band z₀ z₁ n).card : ℝ) ≤ ∑ q ∈ band z₀ z₁ n, wp p q := by
          have h1 : (∑ q ∈ band z₀ z₁ n, (1:ℝ)) ≤ ∑ q ∈ band z₀ z₁ n, wp p q := by
            refine Finset.sum_le_sum ?_
            intro q hq
            have hqr : rough z₀ (n / q) := rough_div hr hq
            have h := (hwp_p q).1
            simpa [if_pos hqr] using h
          simpa using h1
        have hWle : W p ≤ 1 - ((band z₀ z₁ n).card : ℝ) / 2 := by
          rw [hWp]
          nlinarith
        rcases Nat.eq_zero_or_pos (band z₀ z₁ n).card with hb0 | hbpos
        · -- band card 0
          have hpowe := band_zero_pow_le (z := z₀) (n := n) hr hb0
          have hk2 : ArithmeticFunction.cardFactors n ≤ 2 := by
            have hlt' : z₁ ^ ArithmeticFunction.cardFactors n < z₁ ^ 3 :=
              lt_of_le_of_lt hpowe hnlt
            have hlt2 := (Nat.pow_lt_pow_iff_right hz1lt).mp hlt'
            omega
          have hk1 : ArithmeticFunction.cardFactors n = 1 := by
            obtain ⟨k, hk⟩ := hod
            omega
          have hnprime : n.Prime := ArithmeticFunction.cardFactors_eq_one_iff_prime.mp hk1
          have hz0n : z₀ ≤ n := hr.2 n hnprime (dvd_refl n)
          have hI1' : (if n.Prime ∧ z₀ ≤ n then (1:ℝ) else 0) = 1 := by
            rw [if_pos ⟨hnprime, hz0n⟩]
          rw [hI1']
          have hW1 : W p ≤ 1 := by
            have h := hWle
            rw [hb0] at h
            norm_num at h
            exact h
          linarith
        · rcases Nat.lt_or_ge (band z₀ z₁ n).card 2 with hb2 | hb2
          · -- band card 1
            have hb1 : (band z₀ z₁ n).card = 1 := by omega
            have hWle1 : W p ≤ 1 / 2 := by
              have h := hWle
              rw [hb1] at h
              norm_num at h
              exact h
            by_cases hsqh : sq z₀ z₁ n
            · have hI3' : (if sq z₀ z₁ n then (1:ℝ) else 0) = 1 := if_pos hsqh
              rw [hI3']
              linarith
            · obtain ⟨q, hqeq⟩ := Finset.card_eq_one.mp hb1
              have hq : q ∈ band z₀ z₁ n := by rw [hqeq]; simp
              have hnosq : ¬ q ^ 2 ∣ n := by
                intro hq2
                have hmem : q ∈ n.primeFactors := (Finset.mem_filter.mp hq).1
                have hqt := Finset.mem_filter.mp hq
                exact hsqh ⟨hr, q, Nat.prime_of_mem_primeFactors hmem, hqt.2.1, hqt.2.2, hq2⟩
              have hpow := band_one_pow_le (z := z₀) (n := n) (q := q) hr hq hb1 hnosq
              have hk3 : ArithmeticFunction.cardFactors n ≤ 3 := by
                by_contra h
                push_neg at h
                have h4 : 4 ≤ ArithmeticFunction.cardFactors n := by omega
                have hexp : z₁ ^ 3 ≤ z₁ ^ (ArithmeticFunction.cardFactors n - 1) := by
                  apply Nat.pow_le_pow_right (by omega : 0 < z₁)
                  omega
                have h2z : 2 * z₁ ^ 3 ≤ z₀ * z₁ ^ (ArithmeticFunction.cardFactors n - 1) :=
                  Nat.mul_le_mul (by omega : 2 ≤ z₀) hexp
                have hz1pos : 0 < z₁ ^ 3 := pow_pos (by omega : 0 < z₁) 3
                omega
              have hk13 : ArithmeticFunction.cardFactors n = 1
                  ∨ ArithmeticFunction.cardFactors n = 3 := by
                obtain ⟨k, hk⟩ := hod
                have hk01 : k = 0 ∨ k = 1 := by omega
                rcases hk01 with rfl | rfl <;> omega
              rcases hk13 with hk1 | hk3eq
              · have hnprime : n.Prime := ArithmeticFunction.cardFactors_eq_one_iff_prime.mp hk1
                have hz0n : z₀ ≤ n := hr.2 n hnprime (dvd_refl n)
                have hI1' : (if n.Prime ∧ z₀ ≤ n then (1:ℝ) else 0) = 1 := by
                  rw [if_pos ⟨hnprime, hz0n⟩]
                rw [hI1']
                linarith
              · have hp3 : p3 z₀ z₁ n := by
                  refine ⟨hr, hk3eq, hb1, ?_⟩
                  intro q' hq' hq'2
                  have hq'q : q' = q := by
                    have : q' ∈ ({q} : Finset ℕ) := hqeq ▸ hq'
                    simpa using this
                  rw [hq'q] at hq'2
                  exact hnosq hq'2
                have hI2' : (if p3 z₀ z₁ n then (1:ℝ) else 0) = 1 := if_pos hp3
                rw [hI2']
                linarith
          · -- band card at least 2
            have hb2r : (2:ℝ) ≤ ((band z₀ z₁ n).card : ℝ) := by exact_mod_cast hb2
            have hW0 : W p ≤ 0 := by nlinarith
            linarith
      · -- not rough
        have hwm0 : wm p ≤ 0 := by
          have h := hwm_p
          simpa [if_neg hr] using h
        have hsum0 : 0 ≤ ∑ q ∈ band z₀ z₁ n, wp p q :=
          Finset.sum_nonneg (fun q _ => (hwp_p q).2)
        have hW0 : W p ≤ 0 := by
          rw [hWp]
          nlinarith
        linarith
  calc (∑ p ∈ P, W p) - (∑ p ∈ P, W p * (-1:ℝ) ^ ArithmeticFunction.cardFactors (N - p))
      = ∑ p ∈ P, W p * (1 - (-1:ℝ) ^ ArithmeticFunction.cardFactors (N - p)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro p _
        ring
    _ ≤ ∑ p ∈ P,
          (2 * (if (N - p).Prime ∧ z₀ ≤ N - p then (1:ℝ) else 0)
            + (if p3 z₀ z₁ (N - p) then (1:ℝ) else 0)
            + (if sq z₀ z₁ (N - p) then (1:ℝ) else 0)) :=
        Finset.sum_le_sum hpt
    _ = 2 * ((P.filter (fun p => (N - p).Prime ∧ z₀ ≤ N - p)).card : ℝ)
          + ((P.filter (fun p => p3 z₀ z₁ (N - p))).card : ℝ)
          + ((P.filter (fun p => sq z₀ z₁ (N - p))).card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_boole, Finset.sum_boole, Finset.sum_boole]

end BlueBridge

theorem Conjectures.Goldbach.BlueChenSignedFiniteBridge :
    let rough := fun z m : ℕ => m ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ m → z ≤ p
    let band := fun z₀ z₁ m : ℕ => m.primeFactors.filter (fun q => z₀ ≤ q ∧ q < z₁)
    let p3 := fun z₀ z₁ m : ℕ => rough z₀ m ∧ ArithmeticFunction.cardFactors m=3 ∧
      (band z₀ z₁ m).card=1 ∧ ∀ q ∈ band z₀ z₁ m, ¬ q^2 ∣ m
    let sq := fun z₀ z₁ m : ℕ => rough z₀ m ∧ ∃ q : ℕ, q.Prime ∧ z₀ ≤ q ∧ q < z₁ ∧ q^2 ∣ m
    ∀ N z₀ z₁ : ℕ, 2 ≤ z₀ → z₀ ≤ z₁ → N < z₁^3 →
    let P := (Finset.range N).filter Nat.Prime
    ∀ (wm : ℕ → ℝ) (wp : ℕ → ℕ → ℝ),
    (∀ p ∈ P, wm p ≤ if rough z₀ (N-p) then (1:ℝ) else 0) →
    (∀ p ∈ P, ∀ q, (if rough z₀ ((N-p)/q) then (1:ℝ) else 0) ≤ wp p q ∧ 0 ≤ wp p q) →
    let W := fun p => wm p-(1/2:ℝ)*∑ q ∈ band z₀ z₁ (N-p), wp p q
    let M := ∑ p ∈ P, W p
    let L := ∑ p ∈ P, W p*(-1:ℝ)^ArithmeticFunction.cardFactors (N-p)
    let T := ((P.filter (fun p => p3 z₀ z₁ (N-p))).card:ℝ)
    let E := ((P.filter (fun p => sq z₀ z₁ (N-p))).card:ℝ)
    M-L ≤ 2*((P.filter (fun p => (N-p).Prime ∧ z₀ ≤ N-p)).card:ℝ)+T+E := by
  exact BlueBridge.bridge_aux

/-! The four original registered claims (`by classical exact ...`), proved by the files above. -/

example : (by
  classical
  exact
    ∀ m z₀ z₁ : ℕ, 0 < m → 2 ≤ z₀ → z₀ ≤ z₁ →
    ∀ a : ℕ → ℝ, ∀ b : ℕ → ℕ → ℝ,
    let band := (Finset.Ico z₀ z₁).filter Nat.Prime
    let W := (∑ d ∈ m.divisors, a d)-(1/2:ℝ)*∑ q ∈ band.filter (fun q => q ∣ m), ∑ d ∈ (m/q).divisors, b q d
    W = ∑ d ∈ m.divisors, (a d-(1/2:ℝ)*∑ q ∈ band.filter (fun q => q ∣ d), b q (d/q))) := by
  exact Conjectures.Goldbach.ChenDivisorExpansion

example : (by
  classical
  exact
    ∀ S C : Finset ℕ, C ⊆ S → ∀ W : ℕ → ℝ, (∀ p ∈ S, W p ≤ if p ∈ C then (1:ℝ) else 0) →
    ∑ p ∈ S, |W p| ≤ 2*(C.card:ℝ)-∑ p ∈ S, W p) := by
  exact Conjectures.Goldbach.RedAChenWeightTotalVariation

example : (by
  classical
  exact
    ∀ d z₀ z₁ K : ℕ, 0 < d → 2 ≤ z₀ → z₀ ≤ z₁ → d < z₀^(K+1) →
    ∀ a : ℕ → ℝ, ∀ b : ℕ → ℕ → ℝ, (∀ e, |a e| ≤ 1) → (∀ q e, |b q e| ≤ 1) →
    |a d-(1/2:ℝ)*∑ q ∈ d.primeFactors.filter (fun q => z₀ ≤ q ∧ q < z₁), b q (d/q)| ≤ 1+(K:ℝ)/2) := by
  exact Conjectures.Goldbach.BlueChenDivisorCoeffBound

example : (by
  classical
  exact
    let rough := fun z m : ℕ => m ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ m → z ≤ p
    let band := fun z₀ z₁ m : ℕ => m.primeFactors.filter (fun q => z₀ ≤ q ∧ q < z₁)
    let p3 := fun z₀ z₁ m : ℕ => rough z₀ m ∧ ArithmeticFunction.cardFactors m=3 ∧ (band z₀ z₁ m).card=1 ∧ ∀ q ∈ band z₀ z₁ m, ¬ q^2 ∣ m
    let sq := fun z₀ z₁ m : ℕ => rough z₀ m ∧ ∃ q : ℕ, q.Prime ∧ z₀ ≤ q ∧ q < z₁ ∧ q^2 ∣ m
    ∀ N z₀ z₁ : ℕ, 2 ≤ z₀ → z₀ ≤ z₁ → N < z₁^3 →
    let P := (Finset.range N).filter Nat.Prime
    ∀ (wm : ℕ → ℝ) (wp : ℕ → ℕ → ℝ),
    (∀ p ∈ P, wm p ≤ if rough z₀ (N-p) then (1:ℝ) else 0) →
    (∀ p ∈ P, ∀ q, (if rough z₀ ((N-p)/q) then (1:ℝ) else 0) ≤ wp p q ∧ 0 ≤ wp p q) →
    let W := fun p => wm p-(1/2:ℝ)*∑ q ∈ band z₀ z₁ (N-p), wp p q
    let M := ∑ p ∈ P, W p
    let L := ∑ p ∈ P, W p*(-1:ℝ)^ArithmeticFunction.cardFactors (N-p)
    let T := ((P.filter (fun p => p3 z₀ z₁ (N-p))).card:ℝ)
    let E := ((P.filter (fun p => sq z₀ z₁ (N-p))).card:ℝ)
    M-L ≤ 2*((P.filter (fun p => (N-p).Prime ∧ z₀ ≤ N-p)).card:ℝ)+T+E) := by
  exact Conjectures.Goldbach.BlueChenSignedFiniteBridge
