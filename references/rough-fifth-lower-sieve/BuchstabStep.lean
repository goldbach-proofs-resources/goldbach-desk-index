/-
# A minimal Buchstab step for Ω-classes

This is the combinatorial engine of a lower-bound (Buchstab/Rosser–Iwaniec)
sieve in the form used by the `Ω = 3` problem:

  `S_k(A, z) = S_k(A, z+1) + S_{k-1}(A_{z+1}, z)`,

where `S_k(A,z)` counts the `z`-rough elements of `A` with exactly `k` prime
factors, and `A_p = {a/p : a ∈ A, p ∣ a}`.  The step is proved for squarefree
`A`; it is one prime at a time, so iterating it over the primes `z₀ < … < z`
produces the usual Buchstab sum.  The iteration is *not* formalised here (that
is the multi-day part); the file isolates and machine-checks the atomic step,
together with the rough-count monotonicity.

Everything is self-contained (`import Mathlib`); no `sorry`.
-/
import Mathlib

open Finset
open scoped BigOperators

namespace RoughFifthLowerSieve

/-! ## 1. Roughness and rough counts -/

/-- `a` has no prime factor at most `z`. -/
def Rough (z a : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ≤ z → ¬ p ∣ a

/-- Decidability of roughness is classical; this instance keeps the `filter`
statements below free of instance-search noise. -/
noncomputable instance roughDecidablePred (z : ℕ) : DecidablePred (Rough z) :=
  fun a => Classical.propDecidable (Rough z a)

lemma rough_mono {z z' a : ℕ} (h : z' ≤ z) (ha : Rough z a) : Rough z' a :=
  fun p hp hpz => ha p hp (le_trans hpz h)

lemma rough_zero (a : ℕ) : Rough 0 a := by
  intro p hp hp0 _
  have hp2 := hp.two_le
  omega

/-- Number of `z`-rough elements of `A`. -/
noncomputable def roughCount (A : Finset ℕ) (z : ℕ) : ℕ := (A.filter (Rough z)).card

lemma roughCount_anti {A : Finset ℕ} {z z' : ℕ} (h : z' ≤ z) :
    roughCount A z ≤ roughCount A z' := by
  apply card_le_card
  intro a ha
  simp only [mem_filter] at ha ⊢
  exact ⟨ha.1, rough_mono h ha.2⟩

/-- If `a` is `z`-rough, the only prime `≤ z+1` which can divide `a` is `z+1`
itself (when it is prime). -/
lemma not_rough_succ_iff {z a : ℕ} (hz : (z+1).Prime) (ha : Rough z a) :
    ¬ Rough (z+1) a ↔ (z+1) ∣ a := by
  constructor
  · intro h
    simp only [Rough, not_forall, not_imp, not_not] at h
    obtain ⟨p, hp, hpz, hpa⟩ := h
    have hpeq : p = z+1 := by
      by_contra hne
      have hlt : p ≤ z := by omega
      exact ha p hp hlt hpa
    simpa [hpeq] using hpa
  · intro hd hr
    exact hr (z+1) hz le_rfl hd

/-! ## 2. The atomic Buchstab identity (without division) -/

theorem roughCount_succ_eq (A : Finset ℕ) {z : ℕ} (hz : (z+1).Prime) :
    roughCount A z = roughCount A (z+1) +
      (A.filter (fun a => Rough z a ∧ (z+1) ∣ a)).card := by
  change (A.filter (Rough z)).card = (A.filter (Rough (z+1))).card +
    (A.filter (fun a => Rough z a ∧ (z+1) ∣ a)).card
  have hset : A.filter (Rough z) =
      (A.filter (Rough (z+1))) ∪ (A.filter (fun a => Rough z a ∧ (z+1) ∣ a)) := by
    ext a
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨haA, hzr⟩
      by_cases h : Rough (z+1) a
      · exact Or.inl ⟨haA, h⟩
      · exact Or.inr ⟨haA, hzr, (not_rough_succ_iff hz hzr).mp h⟩
    · rintro (⟨haA, h⟩ | ⟨haA, hzr, hd⟩)
      · exact ⟨haA, rough_mono (Nat.le_succ z) h⟩
      · exact ⟨haA, hzr⟩
  have hdisj : Disjoint (A.filter (Rough (z+1)))
      (A.filter (fun a => Rough z a ∧ (z+1) ∣ a)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨_, hr⟩ := mem_filter.mp ha
    obtain ⟨_, _, hd⟩ := mem_filter.mp hb
    exact hr (z+1) hz le_rfl hd
  rw [hset, card_union_of_disjoint hdisj]

/-! ## 3. Division by the new prime -/

/-- `A/p = {a/p : a ∈ A, p ∣ a}`. -/
def divFinset (A : Finset ℕ) (p : ℕ) : Finset ℕ :=
  (A.filter (fun a => p ∣ a)).image (fun a => a / p)

lemma mem_divFinset {A : Finset ℕ} {p b : ℕ} :
    b ∈ divFinset A p ↔ ∃ a ∈ A, p ∣ a ∧ a / p = b := by
  simp only [divFinset, mem_image, mem_filter]
  constructor
  · rintro ⟨a, ⟨ha, hpa⟩, rfl⟩
    exact ⟨a, ha, hpa, rfl⟩
  · rintro ⟨a, ha, hpa, rfl⟩
    exact ⟨a, ⟨ha, hpa⟩, rfl⟩

lemma div_inj_on {p a b : ℕ} (hpa : p ∣ a) (hpb : p ∣ b) (h : a / p = b / p) :
    a = b := by
  calc a = p * (a / p) := (Nat.mul_div_cancel' hpa).symm
    _ = p * (b / p) := by rw [h]
    _ = b := Nat.mul_div_cancel' hpb

lemma rough_div {z p a : ℕ} (_hpz : z < p) (ha : Rough z a) (hpa : p ∣ a) :
    Rough z (a / p) := by
  intro q hq hqz hqd
  have hqa : q ∣ a := by
    have h : q ∣ p * (a / p) := dvd_mul_of_dvd_right hqd p
    simpa [Nat.mul_div_cancel' hpa] using h
  exact ha q hq hqz hqa

lemma rough_of_rough_div {z p a : ℕ} (hp : p.Prime) (hpz : z < p) (hpa : p ∣ a)
    (h : Rough z (a / p)) : Rough z a := by
  intro q hq hqz hqd
  have hq' : q ∣ p * (a / p) := by
    rw [← Nat.mul_div_cancel' hpa] at hqd
    exact hqd
  rcases (Nat.Prime.dvd_mul hq).mp hq' with hqp | hqap
  · have hqp' : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
    omega
  · exact h q hq hqz hqap

lemma squarefree_divFinset {A : Finset ℕ} {p : ℕ}
    (hA : ∀ a ∈ A, Squarefree a) : ∀ b ∈ divFinset A p, Squarefree b := by
  intro b hb
  obtain ⟨a, ha, hpa, rfl⟩ := mem_divFinset.mp hb
  exact Squarefree.squarefree_of_dvd (Nat.div_dvd_of_dvd hpa) (hA a ha)

/-- **Buchstab step with division.**  For prime `p = z+1`,
`S(A,z) = S(A,z+1) + S(A/p, z)`. -/
theorem roughCount_succ_eq_div (A : Finset ℕ) {z : ℕ} (hz : (z+1).Prime) :
    roughCount A z = roughCount A (z+1) + roughCount (divFinset A (z+1)) z := by
  classical
  nth_rewrite 1 [roughCount_succ_eq A hz]
  let p := z+1
  have hp : p.Prime := hz
  have hpz : z < p := Nat.lt_succ_self z
  have h : (A.filter (fun a => Rough z a ∧ p ∣ a)).card = roughCount (divFinset A p) z := by
    have hmem : ∀ a ∈ A.filter (fun a => Rough z a ∧ p ∣ a),
        a / p ∈ (divFinset A p).filter (Rough z) := by
      intro a ha
      obtain ⟨haA, hzr, hpa⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_divFinset.mpr ⟨a, haA, hpa, rfl⟩,
        rough_div hpz hzr hpa⟩
    have hinj : ∀ a₁ ∈ A.filter (fun a => Rough z a ∧ p ∣ a),
        ∀ a₂ ∈ A.filter (fun a => Rough z a ∧ p ∣ a),
        a₁ / p = a₂ / p → a₁ = a₂ := by
      intro a₁ h₁ a₂ h₂ heq
      exact div_inj_on (mem_filter.mp h₁).2.2 (mem_filter.mp h₂).2.2 heq
    have hsurj : ∀ b ∈ (divFinset A p).filter (Rough z),
        ∃ a, ∃ _ha : a ∈ A.filter (fun a => Rough z a ∧ p ∣ a), a / p = b := by
      intro b hb
      obtain ⟨hbdiv, hbr⟩ := mem_filter.mp hb
      obtain ⟨a, haA, hpa, rfl⟩ := mem_divFinset.mp hbdiv
      exact ⟨a, mem_filter.mpr ⟨haA, rough_of_rough_div hp hpz hpa hbr, hpa⟩, rfl⟩
    exact Finset.card_bij (fun a _ => a / p) hmem hinj hsurj
  change roughCount A (z+1) + (A.filter (fun a => Rough z a ∧ p ∣ a)).card =
    roughCount A (z+1) + roughCount (divFinset A p) z
  rw [h]

/-! ## 4. The Ω = 3 chain -/

/-- `z`-rough elements of `A` with exactly `k` prime factors. -/
noncomputable def omegaRoughCount (A : Finset ℕ) (k z : ℕ) : ℕ :=
  (A.filter (fun a => Rough z a ∧ ArithmeticFunction.cardFactors a = k)).card

theorem omegaRoughCount_succ_eq (A : Finset ℕ) {k z : ℕ} (hz : (z+1).Prime) :
    omegaRoughCount A k z = omegaRoughCount A k (z+1) +
      (A.filter (fun a => Rough z a ∧ (z+1) ∣ a ∧
        ArithmeticFunction.cardFactors a = k)).card := by
  classical
  change (A.filter (fun a => Rough z a ∧ ArithmeticFunction.cardFactors a = k)).card =
    (A.filter (fun a => Rough (z+1) a ∧ ArithmeticFunction.cardFactors a = k)).card +
      (A.filter (fun a => Rough z a ∧ (z+1) ∣ a ∧
        ArithmeticFunction.cardFactors a = k)).card
  have hset : A.filter (fun a => Rough z a ∧ ArithmeticFunction.cardFactors a = k) =
      (A.filter (fun a => Rough (z+1) a ∧ ArithmeticFunction.cardFactors a = k)) ∪
      (A.filter (fun a => Rough z a ∧ (z+1) ∣ a ∧
        ArithmeticFunction.cardFactors a = k)) := by
    ext a
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨haA, hzr, hk⟩
      by_cases h : Rough (z+1) a
      · exact Or.inl ⟨haA, h, hk⟩
      · exact Or.inr ⟨haA, hzr, (not_rough_succ_iff hz hzr).mp h, hk⟩
    · rintro (⟨haA, h, hk⟩ | ⟨haA, hzr, hd, hk⟩)
      · exact ⟨haA, rough_mono (Nat.le_succ z) h, hk⟩
      · exact ⟨haA, hzr, hk⟩
  have hdisj : Disjoint (A.filter (fun a => Rough (z+1) a ∧
        ArithmeticFunction.cardFactors a = k))
      (A.filter (fun a => Rough z a ∧ (z+1) ∣ a ∧
        ArithmeticFunction.cardFactors a = k)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨_, hr, _⟩ := mem_filter.mp ha
    obtain ⟨_, _, hd, _⟩ := mem_filter.mp hb
    exact hr (z+1) hz le_rfl hd
  rw [hset, card_union_of_disjoint hdisj]

lemma cardFactors_div_of_squarefree {p a : ℕ} (hp : p.Prime) (hsq : Squarefree a)
    (hpa : p ∣ a) :
    ArithmeticFunction.cardFactors (a / p) = ArithmeticFunction.cardFactors a - 1 := by
  have ha0 : a ≠ 0 := hsq.ne_zero
  have hdiv0 : a / p ≠ 0 := by
    intro h
    apply ha0
    rw [← Nat.mul_div_cancel' hpa, h, mul_zero]
  have hmul : p * (a / p) = a := Nat.mul_div_cancel' hpa
  have hc := ArithmeticFunction.cardFactors_mul hp.ne_zero hdiv0
  rw [hmul, ArithmeticFunction.cardFactors_apply_prime hp] at hc
  omega

/-- The additive form of the previous lemma. -/
lemma cardFactors_eq_div_add_one {p a : ℕ} (hp : p.Prime) (hsq : Squarefree a)
    (hpa : p ∣ a) :
    ArithmeticFunction.cardFactors a = ArithmeticFunction.cardFactors (a / p) + 1 := by
  have ha0 : a ≠ 0 := hsq.ne_zero
  have hdiv0 : a / p ≠ 0 := by
    intro h
    apply ha0
    rw [← Nat.mul_div_cancel' hpa, h, mul_zero]
  have hc := ArithmeticFunction.cardFactors_mul hp.ne_zero hdiv0
  rw [Nat.mul_div_cancel' hpa, ArithmeticFunction.cardFactors_apply_prime hp] at hc
  omega

/-- **The Ω = 3 Buchstab step.**  For `k ≥ 1` and prime `p = z+1`,

`S_k(A,z) = S_k(A,z+1) + S_{k-1}(A/p, z)`,

for squarefree `A`.  In particular `S_3(A,z) = S_3(A,z+1) + S_2(A/p,z)`:
the `Ω = 3` lower sieve trades the new prime against an `Ω = 2` count on the
divided set. -/
theorem omegaRoughCount_succ_eq_div (A : Finset ℕ) {k z : ℕ} (hk : 1 ≤ k)
    (hz : (z+1).Prime) (hA : ∀ a ∈ A, Squarefree a) :
    omegaRoughCount A k z =
      omegaRoughCount A k (z+1) +
        omegaRoughCount (divFinset A (z+1)) (k-1) z := by
  classical
  nth_rewrite 1 [omegaRoughCount_succ_eq A hz]
  let p := z+1
  have hp : p.Prime := hz
  have hpz : z < p := Nat.lt_succ_self z
  have hsf (a : ℕ) (ha : a ∈ A) : Squarefree a := hA a ha
  have h : (A.filter (fun a => Rough z a ∧ p ∣ a ∧
        ArithmeticFunction.cardFactors a = k)).card =
      omegaRoughCount (divFinset A p) (k-1) z := by
    have hmem : ∀ a ∈ A.filter (fun a => Rough z a ∧ p ∣ a ∧
          ArithmeticFunction.cardFactors a = k),
        a / p ∈ (divFinset A p).filter (fun b => Rough z b ∧
          ArithmeticFunction.cardFactors b = k-1) := by
      intro a ha
      obtain ⟨haA, hzr, hpa, hka⟩ := mem_filter.mp ha
      refine mem_filter.mpr ⟨mem_divFinset.mpr ⟨a, haA, hpa, rfl⟩,
        rough_div hpz hzr hpa, ?_⟩
      rw [cardFactors_div_of_squarefree hp (hsf a haA) hpa, hka]
    have hinj : ∀ a₁ ∈ A.filter (fun a => Rough z a ∧ p ∣ a ∧
          ArithmeticFunction.cardFactors a = k),
        ∀ a₂ ∈ A.filter (fun a => Rough z a ∧ p ∣ a ∧
          ArithmeticFunction.cardFactors a = k),
        a₁ / p = a₂ / p → a₁ = a₂ := by
      intro a₁ h₁ a₂ h₂ heq
      exact div_inj_on (mem_filter.mp h₁).2.2.1 (mem_filter.mp h₂).2.2.1 heq
    have hsurj : ∀ b ∈ (divFinset A p).filter (fun b => Rough z b ∧
          ArithmeticFunction.cardFactors b = k-1),
        ∃ a, ∃ _ha : a ∈ A.filter (fun a => Rough z a ∧ p ∣ a ∧
          ArithmeticFunction.cardFactors a = k), a / p = b := by
      intro b hb
      obtain ⟨hbdiv, hbr, hbk⟩ := mem_filter.mp hb
      obtain ⟨a, haA, hpa, rfl⟩ := mem_divFinset.mp hbdiv
      have hca : ArithmeticFunction.cardFactors a = k := by
        have hcfg := cardFactors_eq_div_add_one hp (hsf a haA) hpa
        omega
      exact ⟨a, mem_filter.mpr ⟨haA, rough_of_rough_div hp hpz hpa hbr, hpa, hca⟩, rfl⟩
    exact Finset.card_bij (fun a _ => a / p) hmem hinj hsurj
  change omegaRoughCount A k (z+1) + (A.filter (fun a => Rough z a ∧ p ∣ a ∧
      ArithmeticFunction.cardFactors a = k)).card =
    omegaRoughCount A k (z+1) + omegaRoughCount (divFinset A p) (k-1) z
  rw [h]

/-- The `Ω = 3` instance used by the frozen task. -/
theorem omega3_buchstab_step (A : Finset ℕ) {z : ℕ} (hz : (z+1).Prime)
    (hA : ∀ a ∈ A, Squarefree a) :
    omegaRoughCount A 3 z =
      omegaRoughCount A 3 (z+1) + omegaRoughCount (divFinset A (z+1)) 2 z :=
  omegaRoughCount_succ_eq_div A (k := 3) (by norm_num) hz hA

end RoughFifthLowerSieve
