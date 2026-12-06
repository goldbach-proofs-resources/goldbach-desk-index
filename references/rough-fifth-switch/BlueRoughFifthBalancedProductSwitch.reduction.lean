import Mathlib

/-!
# Blue · balanced rough triple-product switch — reduction skeleton

Target task: `L-goldbach-blue-rough-fifth-balanced-product-switch` (module
`Conjectures.Goldbach.BlueRoughFifthBalancedProductSwitch`).

**This file does not prove the frozen statement.**  It isolates, in machine-checked
form, the exact analytic input that is missing.

* `switchSum N` is the signed switch sum of the task statement (same definitions);
* `primeTriples N` counts the box triples whose residual `N - u*v*w` is prime;
* `modelSum N` is the local model `∑ (6/5) * 2 * C₂ * D (a*N) / log p`;
* `siftedTriples N z` counts the box triples whose residual is coprime to the primorial
  of the primes `< z` that do not divide `N` (the input set of a linear sieve).

Proved unconditionally here:

* every summand is `≤ 1`, hence `switchSum N ≤ #(box N)`;
* `switchSum N = #primeTriples N - modelSum N`;
* a prime residual is automatically coprime to the primorial,
  hence `#primeTriples ≤ #siftedTriples`;
* the residual recovers the box triple (its smallest prime factor is the first
  coordinate), hence distinct triples have distinct residuals and `#primeTriples ≤ #cands`.

The single unproved input is the linear-sieve upper bound for the triple weight, stated as
the explicit hypothesis of `frozen_of_sieve_bound`.
-/

open Finset
open scoped BigOperators

namespace Conjectures.Goldbach.BalancedSwitch

/-! ### 1. Definitions -/

/-- The twin-prime constant of the frozen statement. -/
noncomputable def C₂ : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1/((p : ℝ) - 1)^2 else 1

/-- The local factor `D` of the frozen statement. -/
noncomputable def D (m : ℕ) : ℝ :=
  ∏ p ∈ m.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1)/((p : ℝ) - 2)

/-- The primes of `[2, N]`. -/
def primeStage (N : ℕ) : Finset ℕ := (Icc 2 N).filter Nat.Prime

/-- The product `a*w = u*v*w` of a box triple. -/
def aw (i : ℕ × ℕ × ℕ) : ℕ := (i.1*i.2.1)*i.2.2

/-- The balanced triple box `B` of the frozen statement. -/
def box (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (primeStage N ×ˢ (primeStage N ×ˢ primeStage N)).filter (fun i =>
    i.1 < i.2.1 ∧ i.2.1 < i.2.2 ∧ N < i.1^5 ∧ N < i.1^4 ∧
      N < (i.1*i.2.1)^2 ∧ (i.1*i.2.1).Coprime N ∧ N < 3*aw i ∧ 3*aw i < 2*N)

/-- The central fifth-rough candidate set `C` of the frozen statement. -/
def cands (N : ℕ) : Finset ℕ :=
  (range N).filter (fun p => p.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧
    1 < N-p ∧ N < (N-p).minFac^5)

/-- The residual `p = N - a*w` attached to a box triple. -/
def resid (N : ℕ) (i : ℕ × ℕ × ℕ) : ℕ := N - aw i

/-- The local model term of the frozen statement. -/
noncomputable def localModel (N : ℕ) (i : ℕ × ℕ × ℕ) : ℝ :=
  (6/5 : ℝ)*2*C₂*D ((i.1*i.2.1)*N)/Real.log (resid N i)

/-- The summand of the frozen statement. -/
noncomputable def switchTerm (N : ℕ) (i : ℕ × ℕ × ℕ) : ℝ :=
  (if (resid N i).Prime then (1 : ℝ) else 0) - localModel N i

/-- The signed switch sum of the frozen statement. -/
noncomputable def switchSum (N : ℕ) : ℝ := ∑ i ∈ box N, switchTerm N i

/-- The local model sum of the frozen statement. -/
noncomputable def modelSum (N : ℕ) : ℝ := ∑ i ∈ box N, localModel N i

/-- Box triples whose residual is prime. -/
def primeTriples (N : ℕ) : Finset (ℕ × ℕ × ℕ) := (box N).filter (fun i => (resid N i).Prime)

/-- Primes `< z` that do not divide `N`. -/
def sievePrimes (N z : ℕ) : Finset ℕ := (range (z+1)).filter (fun q => q.Prime ∧ ¬ q ∣ N)

/-- Their product. -/
def primorial (N z : ℕ) : ℕ := ∏ q ∈ sievePrimes N z, q

/-- Box triples whose residual is coprime to the primorial: the sifted set. -/
def siftedTriples (N z : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (box N).filter (fun i => Nat.Coprime (resid N i) (primorial N z))

/-- The frozen statement, in terms of the definitions above. -/
def FrozenStatement : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
    switchSum N ≤ ε * ((cands N).card : ℝ)

/-! ### 2. The constant and the local factor -/

lemma C₂_nonneg : 0 ≤ C₂ := by
  unfold C₂
  refine tprod_nonneg fun p => ?_
  split_ifs with h
  · have hp : (2 : ℝ) < (p : ℝ) := by exact_mod_cast h.2
    have h2 : (0 : ℝ) < ((p : ℝ) - 1)^2 := by
      have : (1 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity
    have hle : 1/((p : ℝ) - 1)^2 ≤ 1 := by
      rw [div_le_one h2]
      nlinarith
    linarith
  · norm_num

lemma D_nonneg (m : ℕ) : 0 ≤ D m := by
  unfold D
  refine Finset.prod_nonneg fun p hp => ?_
  obtain ⟨-, hp2⟩ := Finset.mem_filter.mp hp
  have h1 : (0 : ℝ) ≤ (p : ℝ) - 1 := by
    have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    linarith
  have h2 : (0 : ℝ) ≤ (p : ℝ) - 2 := by
    have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    linarith
  exact div_nonneg h1 h2

/-! ### 3. Unpacking the box -/

lemma mem_primeStage {N p : ℕ} : p ∈ primeStage N ↔ 2 ≤ p ∧ p ≤ N ∧ p.Prime := by
  unfold primeStage
  simp only [Finset.mem_filter, Finset.mem_Icc]
  tauto

lemma aw_eq (i : ℕ × ℕ × ℕ) : aw i = i.1*(i.2.1*i.2.2) := by
  simp [aw, Nat.mul_assoc]

lemma mem_box {N : ℕ} {i : ℕ × ℕ × ℕ} (hi : i ∈ box N) :
    i.1.Prime ∧ i.2.1.Prime ∧ i.2.2.Prime ∧ i.1 < i.2.1 ∧ i.2.1 < i.2.2 ∧
      N < i.1^5 ∧ N < i.1^4 ∧ N < (i.1*i.2.1)^2 ∧ (i.1*i.2.1).Coprime N ∧
      N < 3*aw i ∧ 3*aw i < 2*N := by
  unfold box at hi
  obtain ⟨hm, hc⟩ := Finset.mem_filter.mp hi
  obtain ⟨h1, h2⟩ := Finset.mem_product.mp hm
  obtain ⟨h3, h4⟩ := Finset.mem_product.mp h2
  obtain ⟨-, -, hup⟩ := mem_primeStage.mp h1
  obtain ⟨-, -, hvp⟩ := mem_primeStage.mp h3
  obtain ⟨-, -, hwp⟩ := mem_primeStage.mp h4
  obtain ⟨huv, hvw, h5, h6, h7, h8, h9, h10⟩ := hc
  exact ⟨hup, hvp, hwp, huv, hvw, h5, h6, h7, h8, h9, h10⟩

lemma aw_le {N : ℕ} {i : ℕ × ℕ × ℕ} (hi : i ∈ box N) : aw i ≤ N := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h⟩ := mem_box hi
  omega

lemma resid_eq {N : ℕ} {i : ℕ × ℕ × ℕ} (hi : i ∈ box N) :
    N - resid N i = aw i := by
  unfold resid
  exact Nat.sub_sub_self (aw_le hi)

/-- The two window inequalities for the residual. -/
lemma window_arith {N aw : ℕ} (h1 : N < 3*aw) (h2 : 3*aw < 2*N) :
    N < 3*(N - aw) ∧ 3*(N - aw) < 2*N := by
  have hle : aw ≤ N := by omega
  omega

lemma resid_window {N : ℕ} {i : ℕ × ℕ × ℕ} (hi : i ∈ box N) :
    N < 3*(resid N i) ∧ 3*(resid N i) < 2*N := by
  obtain ⟨-, -, -, -, -, -, -, -, -, haw1, haw2⟩ := mem_box hi
  exact window_arith haw1 haw2

lemma one_lt_resid {N : ℕ} {i : ℕ × ℕ × ℕ} (hi : i ∈ box N) (hN : 4 ≤ N) :
    1 < resid N i := by
  have h := (resid_window hi).1
  omega

lemma resid_pos {N : ℕ} {i : ℕ × ℕ × ℕ} (hi : i ∈ box N) : 0 < resid N i := by
  have h := (resid_window hi).1
  omega

lemma resid_le_N (N : ℕ) (i : ℕ × ℕ × ℕ) : resid N i ≤ N := Nat.sub_le _ _

lemma resid_log_pos {N : ℕ} {i : ℕ × ℕ × ℕ} (hi : i ∈ box N) (hN : 4 ≤ N) :
    0 < Real.log (resid N i) := by
  have h : (1 : ℝ) < (resid N i : ℝ) := by exact_mod_cast one_lt_resid hi hN
  exact Real.log_pos h

lemma resid_log_le {N : ℕ} {i : ℕ × ℕ × ℕ} (hi : i ∈ box N) (hN : 4 ≤ N) :
    Real.log (resid N i) ≤ Real.log N := by
  apply Real.log_le_log
  · have : (0 : ℝ) < (resid N i : ℝ) := by exact_mod_cast resid_pos hi
    exact this
  · exact_mod_cast resid_le_N N i

/-! ### 4. Each summand is at most one -/

lemma localModel_nonneg {N : ℕ} {i : ℕ × ℕ × ℕ} (hi : i ∈ box N) (hN : 4 ≤ N) :
    0 ≤ localModel N i := by
  unfold localModel
  have hlog := resid_log_pos hi hN
  have hC := C₂_nonneg
  have hD := D_nonneg ((i.1*i.2.1)*N)
  apply div_nonneg
  · have h65 : (0 : ℝ) ≤ (6/5 : ℝ)*2 := by norm_num
    exact mul_nonneg (mul_nonneg h65 hC) hD
  · exact hlog.le

lemma switchTerm_le_one {N : ℕ} {i : ℕ × ℕ × ℕ} (hi : i ∈ box N) (hN : 4 ≤ N) :
    switchTerm N i ≤ 1 := by
  have hmodel := localModel_nonneg hi hN
  have hite : (if (resid N i).Prime then (1 : ℝ) else 0) ≤ 1 := by
    split_ifs <;> norm_num
  unfold switchTerm
  linarith

lemma switchSum_le_box_card {N : ℕ} (hN : 4 ≤ N) : switchSum N ≤ ((box N).card : ℝ) := by
  calc switchSum N ≤ ∑ _i ∈ box N, (1 : ℝ) :=
        Finset.sum_le_sum fun i hi => switchTerm_le_one hi hN
    _ = ((box N).card : ℝ) := by simp

/-! ### 5. Splitting the signed sum -/

lemma sum_ite_prime (N : ℕ) :
    (∑ i ∈ box N, (if (resid N i).Prime then (1 : ℝ) else 0))
      = ((primeTriples N).card : ℝ) := by
  unfold primeTriples
  exact (Finset.natCast_card_filter (fun i => (resid N i).Prime) (box N)).symm

lemma switchSum_eq (N : ℕ) :
    switchSum N
      = (∑ i ∈ box N, (if (resid N i).Prime then (1 : ℝ) else 0)) - modelSum N := by
  unfold switchSum switchTerm modelSum
  rw [Finset.sum_sub_distrib]

lemma switchSum_le_primeTriples (N : ℕ) (hN : 4 ≤ N) :
    switchSum N ≤ ((primeTriples N).card : ℝ) := by
  have hmodel : 0 ≤ modelSum N :=
    Finset.sum_nonneg fun i hi => localModel_nonneg hi hN
  rw [switchSum_eq, sum_ite_prime]
  linarith

/-! ### 6. A prime residual is coprime to the primorial -/

lemma prime_coprime_primorial {N z p : ℕ} (hN : 4 ≤ N) (hz : z ≤ N/3)
    (hp : p.Prime) (hlo : N < 3*p) :
    Nat.Coprime p (primorial N z) := by
  unfold primorial
  refine Nat.Coprime.prod_right fun q hq => ?_
  obtain ⟨hqrange, hqq, -⟩ := Finset.mem_filter.mp hq
  rw [Nat.coprime_comm]
  refine (Nat.coprime_primes hqq hp).mpr ?_
  rintro rfl
  have hqle : q ≤ z := by
    have := Finset.mem_range.mp hqrange
    omega
  omega

lemma primeTriples_le_sifted {N z : ℕ} (hN : 4 ≤ N) (hz : z ≤ N/3) :
    ((primeTriples N).card : ℝ) ≤ ((siftedTriples N z).card : ℝ) := by
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro i hi
  unfold primeTriples at hi
  obtain ⟨hibox, hipp⟩ := Finset.mem_filter.mp hi
  unfold siftedTriples
  refine Finset.mem_filter.mpr ⟨hibox, ?_⟩
  exact prime_coprime_primorial hN hz hipp (resid_window hibox).1

/-! ### 7. The missing sieve input implies the frozen statement -/

/-- **Main reduction.**  A linear-sieve upper bound for the balanced triple weight with the
local model as main term implies the frozen switch bound.  The hypothesis is exactly the
output of a one-dimensional upper-bound sieve (Selberg / Rosser) applied to the residual
`N - u*v*w` over the box; the frozen statement asks for the sharp constant `6/5` where the
sieve supplies `F(s) = 2 e^γ / s` at sieve level `s`. -/
theorem frozen_of_sieve_bound (z : ℕ → ℕ) (hz : ∀ N, z N ≤ N/3)
    (hsieve : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      ((siftedTriples N (z N)).card : ℝ) ≤ modelSum N + ε * ((cands N).card : ℝ)) :
    FrozenStatement := by
  intro ε hε
  obtain ⟨N₀, hN₀, h⟩ := hsieve ε hε
  refine ⟨N₀, hN₀, fun N hN he => ?_⟩
  have hN4 : 4 ≤ N := le_trans hN₀ hN
  have hpt : switchSum N ≤ ((primeTriples N).card : ℝ) := switchSum_le_primeTriples N hN4
  have hsif : ((primeTriples N).card : ℝ) ≤ ((siftedTriples N (z N)).card : ℝ) :=
    primeTriples_le_sifted hN4 (hz N)
  have hmodel : 0 ≤ modelSum N :=
    Finset.sum_nonneg fun i hi => localModel_nonneg hi hN4
  have hsplit := switchSum_eq N
  have hsum := sum_ite_prime N
  have hgot := h N hN he
  linarith [hsplit, hsum, hpt, hsif, hmodel, hgot]

/-! ### 8. The residual recovers the triple: injection into `C` -/

lemma prime_dvd_mul_prime {p v w : ℕ} (hp : p.Prime) (hv : v.Prime) (hw : w.Prime)
    (h : p ∣ v*w) : p = v ∨ p = w := by
  rcases (Nat.Prime.dvd_mul hp).mp h with h' | h'
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp hv).mp h')
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp hw).mp h')

lemma minFac_mul_prime {v w : ℕ} (hv : v.Prime) (hw : w.Prime) (hvw : v < w) :
    (v*w).minFac = v := by
  have hle : (v*w).minFac ≤ v := Nat.minFac_le_of_dvd hv.two_le (dvd_mul_right v w)
  have hne : v*w ≠ 1 := by
    have h4 : 4 ≤ v*w := Nat.mul_le_mul hv.two_le hw.two_le
    omega
  have hprime : (v*w).minFac.Prime := Nat.minFac_prime hne
  have hd : (v*w).minFac ∣ v*w := Nat.minFac_dvd (v*w)
  rcases prime_dvd_mul_prime hprime hv hw hd with h | h
  · exact h
  · have hlt : v < (v*w).minFac := by rw [h]; exact hvw
    exact absurd hle (not_le.mpr hlt)

lemma minFac_triple {u v w : ℕ} (hu : u.Prime) (hv : v.Prime) (hw : w.Prime)
    (h1 : u < v) (h2 : v < w) : (u*(v*w)).minFac = u := by
  have hvm : (v*w).minFac = v := minFac_mul_prime hv hw h2
  have hle : (u*(v*w)).minFac ≤ u := Nat.minFac_le_of_dvd hu.two_le (dvd_mul_right u (v*w))
  have hne : u*(v*w) ≠ 1 := by
    have h4 : 4 ≤ v*w := Nat.mul_le_mul hv.two_le hw.two_le
    have h8 : 8 ≤ u*(v*w) := by
      calc 8 = 2*4 := by norm_num
        _ ≤ u*(v*w) := Nat.mul_le_mul hu.two_le h4
    omega
  have hprime : (u*(v*w)).minFac.Prime := Nat.minFac_prime hne
  have hd : (u*(v*w)).minFac ∣ u*(v*w) := Nat.minFac_dvd (u*(v*w))
  rcases (Nat.Prime.dvd_mul hprime).mp hd with h | h
  · exact (Nat.prime_dvd_prime_iff_eq hprime hu).mp h
  · rcases prime_dvd_mul_prime hprime hv hw h with h' | h'
    · have hlt : u < (u*(v*w)).minFac := by rw [h']; exact h1
      exact absurd hle (not_le.mpr hlt)
    · have hlt : u < (u*(v*w)).minFac := by rw [h']; omega
      exact absurd hle (not_le.mpr hlt)

lemma minFac_aw {N : ℕ} {i : ℕ × ℕ × ℕ} (hi : i ∈ box N) : (aw i).minFac = i.1 := by
  obtain ⟨hu, hv, hw, huv, hvw, -, -, -, -, -, -⟩ := mem_box hi
  rw [aw_eq]
  exact minFac_triple hu hv hw huv hvw

lemma minFac_sub_resid {N : ℕ} {i : ℕ × ℕ × ℕ} (hi : i ∈ box N) :
    (N - resid N i).minFac = i.1 := by
  rw [show N - resid N i = aw i from Nat.sub_sub_self (aw_le hi)]
  exact minFac_aw hi

lemma primeTriples_mem_cands {N : ℕ} {i : ℕ × ℕ × ℕ} (hi : i ∈ primeTriples N) (hN : 4 ≤ N) :
    resid N i ∈ cands N := by
  unfold primeTriples at hi
  obtain ⟨hibox, hipp⟩ := Finset.mem_filter.mp hi
  obtain ⟨hu, -, -, -, -, -, hu4, -, -, -, -⟩ := mem_box hibox
  have hwin := resid_window hibox
  have hmin : (N - resid N i).minFac = i.1 := minFac_sub_resid hibox
  have hpow : N < (N - resid N i).minFac^5 := by
    rw [hmin]
    have h45 : i.1^4 ≤ i.1^5 := pow_le_pow_right₀ hu.one_le (by norm_num)
    linarith
  have hlt : resid N i < N := by
    have h1 : N < 3*(resid N i) := hwin.1
    have h2 : resid N i ≤ N := resid_le_N N i
    omega
  have hgt : 1 < N - resid N i := by
    have h2 : 3*(resid N i) < 2*N := hwin.2
    have h3 : resid N i ≤ N := resid_le_N N i
    have h4 : 4 ≤ N := hN
    omega
  unfold cands
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hipp, hwin.1, hwin.2, hgt, hpow⟩

lemma primeTriples_inj {N : ℕ} {i j : ℕ × ℕ × ℕ}
    (hi : i ∈ primeTriples N) (hj : j ∈ primeTriples N) (heq : resid N i = resid N j) :
    i = j := by
  have hib : i ∈ box N := (Finset.mem_filter.mp hi).1
  have hjb : j ∈ box N := (Finset.mem_filter.mp hj).1
  obtain ⟨hiu, hiv, hiw, hiuw, hivw, -, -, -, -, -, -⟩ := mem_box hib
  obtain ⟨hju, hjv, hjw, hjuw, hjvw, -, -, -, -, -, -⟩ := mem_box hjb
  have hprodi : N - resid N i = aw i := resid_eq hib
  have hprodj : N - resid N j = aw j := resid_eq hjb
  have haw : aw i = aw j := by rw [← hprodi, ← hprodj, heq]
  have hNprod : i.1*(i.2.1*i.2.2) = j.1*(j.2.1*j.2.2) := by
    rw [← aw_eq, ← aw_eq]; exact haw
  have hui : (i.1*(i.2.1*i.2.2)).minFac = i.1 := minFac_triple hiu hiv hiw hiuw hivw
  have huj : (j.1*(j.2.1*j.2.2)).minFac = j.1 := minFac_triple hju hjv hjw hjuw hjvw
  have hu : i.1 = j.1 := by rw [← hui, ← huj, hNprod]
  have hcof : i.2.1*i.2.2 = j.2.1*j.2.2 := by
    have h1 : i.1*(i.2.1*i.2.2) = i.1*(j.2.1*j.2.2) := by rw [hNprod, hu]
    exact Nat.eq_of_mul_eq_mul_left hiu.pos h1
  have hvi : (i.2.1*i.2.2).minFac = i.2.1 := minFac_mul_prime hiv hiw hivw
  have hvj : (j.2.1*j.2.2).minFac = j.2.1 := minFac_mul_prime hjv hjw hjvw
  have hv : i.2.1 = j.2.1 := by rw [← hvi, ← hvj, hcof]
  have hw : i.2.2 = j.2.2 := by
    have h1 : i.2.1*i.2.2 = i.2.1*j.2.2 := by rw [hcof, hv]
    exact Nat.eq_of_mul_eq_mul_left hiv.pos h1
  exact Prod.ext hu (Prod.ext hv hw)

lemma primeTriples_card_le_cands {N : ℕ} (hN : 4 ≤ N) :
    ((primeTriples N).card : ℝ) ≤ ((cands N).card : ℝ) := by
  have hcard : (primeTriples N).card ≤ (cands N).card := by
    refine Finset.card_le_card_of_injOn (fun i => resid N i) ?_ ?_
    · intro i hi
      exact primeTriples_mem_cands hi hN
    · intro i hi j hj heq
      exact primeTriples_inj hi hj heq
  exact_mod_cast hcard

/-! ### 9. The frozen statement verbatim -/

/-- The frozen proposition exactly as frozen in `balanced_switch.json`. -/
def FrozenStatementVerbatim : Prop :=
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
      u < v ∧ v < w ∧ N < u^5 ∧ N < u^4 ∧
        N < a^2 ∧ a.Coprime N ∧ N < 3*a*w ∧ 3*a*w < 2*N)
    let C := (Finset.range N).filter (fun p => p.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧
      1 < N-p ∧ N < (N-p).minFac^5)
    (∑ i ∈ B,
      let a := i.1*i.2.1
      let p := N-a*i.2.2
      (if p.Prime then (1 : ℝ) else 0) - (6/5 : ℝ)*2*C₂*D (a*N)/Real.log p)
        ≤ ε*(C.card : ℝ)

/-- `FrozenStatement` is the frozen proposition with the `let` binders named. -/
theorem frozenStatement_iff : FrozenStatement ↔ FrozenStatementVerbatim := by
  simp only [FrozenStatement, FrozenStatementVerbatim, switchSum, switchTerm, localModel,
    box, cands, resid, aw, primeStage, Finset.product, Nat.mul_assoc]
  exact Iff.rfl

end Conjectures.Goldbach.BalancedSwitch
