/-
Skeleton / conditional reduction for the frozen task

  L-goldbach-blue-rough-fifth-small-product-switch

The frozen conclusion is a *sharp coefficient-one upper bound* for a binary
prime-pair count (the "parity barrier" input); see REPORT-small.md for the
quantitative discussion.  This file compiles and contains the unconditional
combinatorial part of the reduction:

* the frozen objects `C₂`, `D`, `B`, `C` are restated verbatim;
* every triple of `B` whose reflected number `N - a*w` is prime injects into `C`,
  so the prime count is at most `|C|` (this needs the least-prime-factor
  recovery `minFac (u*v*w) = u`);
* the frozen left side decomposes exactly as `primeSum - modelSum`;
* the frozen statement follows from the sharp upper bound
  `forall eps > 0, eventually primeSum <= modelSum + eps * |C|`.

No `sorry`, no `axiom`, no `native_decide`.
-/
import Mathlib

open Finset
open scoped BigOperators

namespace Conjectures.Goldbach.SmallProductSwitch

/-- Twin-prime (Euler) constant, verbatim as in the frozen statement. -/
noncomputable def C₂ : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1

/-- The local multiplier `D`, verbatim. -/
noncomputable def D (m : ℕ) : ℝ :=
  ∏ p ∈ m.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2)

/-- The frozen box `B` of prime triples (same term as `P.product (P.product P)`). -/
def B (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  let P := (Finset.Icc 2 N).filter Nat.Prime
  (P ×ˢ (P ×ˢ P)).filter (fun i =>
    let u := i.1
    let v := i.2.1
    let w := i.2.2
    let a := u*v
    u < v ∧ v < w ∧ N < u^5 ∧ u^4 ≤ N ∧
      a^12 ≤ N^5 ∧ a.Coprime N ∧ N < 3*a*w ∧ 3*a*w < 2*N)

/-- The frozen central candidate set `C`. -/
def C (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun p => p.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧
    1 < N-p ∧ N < (N-p).minFac^5)

/-- The reflected number `N - a*w`. -/
def pval (N : ℕ) (i : ℕ × ℕ × ℕ) : ℕ := N - i.1*i.2.1*i.2.2

/-- The local model sum. -/
noncomputable def modelSum (N : ℕ) : ℝ :=
  ∑ i ∈ B N, 2*C₂*D ((i.1*i.2.1)*N)/Real.log (pval N i)

/-- The prime-indicator sum (the first half of the frozen left side). -/
noncomputable def primeSum (N : ℕ) : ℝ :=
  ∑ i ∈ B N, (if (pval N i).Prime then (1 : ℝ) else 0)

/-- The frozen left side. -/
noncomputable def lhsSum (N : ℕ) : ℝ :=
  ∑ i ∈ B N, ((if (pval N i).Prime then (1 : ℝ) else 0)
    - 2*C₂*D ((i.1*i.2.1)*N)/Real.log (pval N i))

/-! ## Elementary arithmetic helpers -/

lemma lt_of_three_mul_lt_two_mul {t N : ℕ} (h : 3*t < 2*N) : t < N := by omega

lemma lt_three_mul_sub {t N : ℕ} (h : 3*t < 2*N) (ht : t ≤ N) : N < 3*(N-t) := by
  have hN : N = (N-t)+t := (Nat.sub_add_cancel ht).symm
  rw [hN] at h ⊢
  omega

lemma three_mul_sub_lt_two_mul {t N : ℕ} (h : N < 3*t) (ht : t ≤ N) : 3*(N-t) < 2*N := by
  have hN : N = (N-t)+t := (Nat.sub_add_cancel ht).symm
  rw [hN] at h ⊢
  omega

lemma sub_lt_self' {t N : ℕ} (h0 : 0 < t) (h : t < N) : N - t < N := by omega

/-! ## Least-prime-factor recovery -/

lemma minFac_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    (p*q).minFac = p := by
  apply le_antisymm
  · exact Nat.minFac_le_of_dvd hp.two_le ⟨q, rfl⟩
  · have hm1 : p*q ≠ 1 := by
      have hge : 2*2 ≤ p*q := Nat.mul_le_mul hp.two_le hq.two_le
      omega
    have hpr : (p*q).minFac.Prime := Nat.minFac_prime hm1
    rcases hpr.dvd_mul.mp (Nat.minFac_dvd (p*q)) with h | h
    · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hpr hp).mp h).symm
    · have hq' : (p*q).minFac = q := (Nat.prime_dvd_prime_iff_eq hpr hq).mp h
      omega

lemma minFac_mul_three {u v w : ℕ} (hu : u.Prime) (hv : v.Prime) (hw : w.Prime)
    (huv : u < v) (hvw : v < w) : (u*v*w).minFac = u := by
  apply le_antisymm
  · exact Nat.minFac_le_of_dvd hu.two_le ⟨v*w, by rw [mul_assoc]⟩
  · have hm1 : u*v*w ≠ 1 := by
      have h1 : 2*2 ≤ u*v := Nat.mul_le_mul hu.two_le hv.two_le
      have h2 : 2*2*2 ≤ u*v*w := Nat.mul_le_mul (by omega : 4 ≤ u*v) hw.two_le
      omega
    have hpr : (u*v*w).minFac.Prime := Nat.minFac_prime hm1
    rcases hpr.dvd_mul.mp (Nat.minFac_dvd (u*v*w)) with h | h
    · rcases hpr.dvd_mul.mp h with h1 | h1
      · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hpr hu).mp h1).symm
      · have hvv : (u*v*w).minFac = v := (Nat.prime_dvd_prime_iff_eq hpr hv).mp h1
        omega
    · have hww : (u*v*w).minFac = w := (Nat.prime_dvd_prime_iff_eq hpr hw).mp h
      omega

/-! ## Membership in the frozen sets -/

lemma mem_B_iff {N : ℕ} {i : ℕ × ℕ × ℕ} :
    i ∈ B N ↔
      2 ≤ i.1 ∧ i.1 ≤ N ∧ i.1.Prime ∧
      2 ≤ i.2.1 ∧ i.2.1 ≤ N ∧ i.2.1.Prime ∧
      2 ≤ i.2.2 ∧ i.2.2 ≤ N ∧ i.2.2.Prime ∧
      i.1 < i.2.1 ∧ i.2.1 < i.2.2 ∧ N < i.1^5 ∧ i.1^4 ≤ N ∧
        (i.1*i.2.1)^12 ≤ N^5 ∧ (i.1*i.2.1).Coprime N ∧
        N < 3*(i.1*i.2.1)*i.2.2 ∧ 3*(i.1*i.2.1)*i.2.2 < 2*N := by
  simp only [B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  tauto

/-- A prime-valued triple of `B` gives a candidate of `C`. -/
theorem prime_mem_C {N : ℕ} (_hN : 4 ≤ N) {i : ℕ × ℕ × ℕ}
    (hi : i ∈ B N) (hp : (pval N i).Prime) : pval N i ∈ C N := by
  rw [mem_B_iff] at hi
  set u := i.1
  set v := i.2.1
  set w := i.2.2
  obtain ⟨hu2, huN, hu, hv2, hvN, hv, hw2, hwN, hw,
    huv, hvw, hu5, hu4, ha12, hcop, h3gt, h3lt⟩ := hi
  have hpv : pval N i = N - u*v*w := rfl
  have h3lt' : 3*(u*v*w) < 2*N := by nlinarith [h3lt]
  have h3gt' : N < 3*(u*v*w) := by nlinarith [h3gt]
  have ht2 : 2 ≤ u*v*w := by
    have h1 : 2*2 ≤ u*v := Nat.mul_le_mul hu2 hv2
    have h2 : 2*2*2 ≤ u*v*w := Nat.mul_le_mul (by omega : 4 ≤ u*v) hw2
    omega
  have htpos : 0 < u*v*w := by omega
  have htlt : u*v*w < N := lt_of_three_mul_lt_two_mul h3lt'
  have htle : u*v*w ≤ N := le_of_lt htlt
  have hplt : pval N i < N := by rw [hpv]; exact sub_lt_self' htpos htlt
  have hgt : N < 3*(pval N i) := by rw [hpv]; exact lt_three_mul_sub h3lt' htle
  have hlt : 3*(pval N i) < 2*N := by rw [hpv]; exact three_mul_sub_lt_two_mul h3gt' htle
  have hone : 1 < N - pval N i := by
    rw [hpv, Nat.sub_sub_self htle]
    omega
  have hminfac : (N - pval N i).minFac = u := by
    rw [hpv, Nat.sub_sub_self htle]
    exact minFac_mul_three hu hv hw huv hvw
  rw [C, Finset.mem_filter]
  refine ⟨Finset.mem_range.mpr hplt, hp, hgt, hlt, hone, ?_⟩
  rw [hminfac]
  exact hu5

/-! ## The unconditional count bound via injectivity -/

theorem pval_injOn {N : ℕ} (_hN : 4 ≤ N) :
    Set.InjOn (pval N) ↑((B N).filter (fun i => (pval N i).Prime)) := by
  intro i hi j hj heq
  rw [Finset.mem_coe, Finset.mem_filter] at hi hj
  obtain ⟨hiB, hip⟩ := hi
  obtain ⟨hjB, hjp⟩ := hj
  rw [mem_B_iff] at hiB hjB
  set u := i.1
  set v := i.2.1
  set w := i.2.2
  set u' := j.1
  set v' := j.2.1
  set w' := j.2.2
  obtain ⟨hu2, huN, hu, hv2, hvN, hv, hw2, hwN, hw,
    huv, hvw, hu5, hu4, ha12, hcop, h3gt, h3lt⟩ := hiB
  obtain ⟨hu2', huN', hu', hv2', hvN', hv', hw2', hwN', hw',
    huv', hvw', hu5', hu4', ha12', hcop', h3gt', h3lt'⟩ := hjB
  have hpv : pval N i = N - u*v*w := rfl
  have hpv' : pval N j = N - u'*v'*w' := rfl
  rw [hpv, hpv'] at heq
  have h3ltA : 3*(u*v*w) < 2*N := by nlinarith [h3lt]
  have h3ltB : 3*(u'*v'*w') < 2*N := by nlinarith [h3lt']
  have htlt : u*v*w < N := lt_of_three_mul_lt_two_mul h3ltA
  have htlt' : u'*v'*w' < N := lt_of_three_mul_lt_two_mul h3ltB
  have hteq : u*v*w = u'*v'*w' := by omega
  have hu_eq : u = u' := by
    have h1 : (u*v*w).minFac = u := minFac_mul_three hu hv hw huv hvw
    have h2 : (u'*v'*w').minFac = u' := minFac_mul_three hu' hv' hw' huv' hvw'
    calc u = (u*v*w).minFac := h1.symm
      _ = (u'*v'*w').minFac := by rw [hteq]
      _ = u' := h2
  have hvwprod : v*w = v'*w' := by
    have h : u*(v*w) = u*(v'*w') := by
      calc u*(v*w) = u*v*w := by ring
        _ = u'*v'*w' := hteq
        _ = u*(v'*w') := by rw [← hu_eq]; ring
    exact Nat.mul_left_cancel (by omega : 0 < u) h
  have hv_eq : v = v' := by
    have h1 : (v*w).minFac = v := minFac_mul_prime hv hw hvw
    have h2 : (v'*w').minFac = v' := minFac_mul_prime hv' hw' hvw'
    calc v = (v*w).minFac := h1.symm
      _ = (v'*w').minFac := by rw [hvwprod]
      _ = v' := h2
  have hw_eq : w = w' := by
    have h : v*w = v*w' := by
      have h' := hvwprod
      rw [← hv_eq] at h'
      exact h'
    exact Nat.mul_left_cancel (by omega : 0 < v) h
  calc i = (u, v, w) := rfl
    _ = (u', v', w') := by rw [hu_eq, hv_eq, hw_eq]
    _ = j := rfl

theorem card_prime_le_C {N : ℕ} (hN : 4 ≤ N) :
    ((B N).filter (fun i => (pval N i).Prime)).card ≤ (C N).card := by
  refine Finset.card_le_card_of_injOn (pval N) ?_ (pval_injOn hN)
  intro i hi
  rw [Finset.mem_coe, Finset.mem_filter] at hi
  exact prime_mem_C hN hi.1 hi.2

/-! ## Exact decomposition and the conditional reduction -/

theorem primeSum_eq_card (N : ℕ) :
    primeSum N = (((B N).filter (fun i => (pval N i).Prime)).card : ℝ) := by
  rw [primeSum, Finset.natCast_card_filter]

theorem lhsSum_eq (N : ℕ) : lhsSum N = primeSum N - modelSum N := by
  rw [lhsSum, primeSum, modelSum, ← Finset.sum_sub_distrib]

/-- Unconditional part: the frozen left side is at most `|C|` minus the model. -/
theorem lhsSum_le_C_sub_model {N : ℕ} (hN : 4 ≤ N) :
    lhsSum N ≤ ((C N).card : ℝ) - modelSum N := by
  rw [lhsSum_eq]
  have h := card_prime_le_C hN
  have h' : primeSum N ≤ ((C N).card : ℝ) := by
    rw [primeSum_eq_card]
    exact_mod_cast h
  linarith

/-- The missing sharp analytic input, with the constant `c` of the box. -/
def SharpUpperBound (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
    primeSum N ≤ c * modelSum N + ε * ((C N).card : ℝ)

/-- The frozen statement follows from the sharp coefficient-one upper bound. -/
theorem main_of_sharp (h : SharpUpperBound 1) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      lhsSum N ≤ ε * ((C N).card : ℝ) := by
  intro ε hε
  obtain ⟨N₀, hN₀, hb⟩ := h ε hε
  refine ⟨N₀, hN₀, ?_⟩
  intro N hN he
  have h1 := hb N hN he
  rw [lhsSum_eq]
  linarith

/-- The same statement written with the frozen `let`-bindings, verbatim. -/
theorem frozen_statement_of_sharp (h : SharpUpperBound 1) :
    (by
      classical
      exact
        let C₂ : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
        let D := fun m : ℕ =>
          ∏ p ∈ m.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2)
        ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
          let P := (Finset.Icc 2 N).filter Nat.Prime
          let B := (P.product (P.product P)).filter (fun i =>
            let u := i.1
            let v := i.2.1
            let w := i.2.2
            let a := u*v
            u < v ∧ v < w ∧ N < u^5 ∧ u^4 ≤ N ∧
              a^12 ≤ N^5 ∧ a.Coprime N ∧ N < 3*a*w ∧ 3*a*w < 2*N)
          let C := (Finset.range N).filter (fun p => p.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧
            1 < N-p ∧ N < (N-p).minFac^5)
          (∑ i ∈ B,
            let a := i.1*i.2.1
            let p := N-a*i.2.2
            (if p.Prime then (1 : ℝ) else 0) - 2*C₂*D (a*N)/Real.log p)
              ≤ ε*(C.card : ℝ)) := by
  exact main_of_sharp h

end Conjectures.Goldbach.SmallProductSwitch
