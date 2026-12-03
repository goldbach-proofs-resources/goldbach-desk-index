import Mathlib
import Conjectures.Goldbach.FareyInitialSieveLower

open Finset

namespace FareyBrun

/-!
# Buchstab decomposition of the middle-window two-dimensional sieve

`window n = Icc ((n+2)/3) (2n/3)` and `sift n z = #{u ∈ window n : (u,n) = 1, minFac(u(n-u)) > z}`.

The content of this file is the **exact combinatorial decomposition** (Buchstab's identity)

  `sift n z = sift n z₀ − Σ_{p ∈ good n z \\ good n z₀} #{u : (u,n)=1, minFac(u(n-u)) = p}`

for `z₀ ≤ z`, together with the symmetric splitting of every fibre into the two branches
`p ∣ u` and `p ∣ (n-u)` (they are exchanged by the involution `u ↦ n-u`), which is what turns
the depth-`z` sieve into a sum of shallower one-dimensional sieves.

No analysis, no asymptotics: everything here is `Finset` bookkeeping.
-/

/-! ### 0. Basic facts about the window -/

/-- The window is symmetric about `n/2`: the two endpoints sum to `n`. -/
theorem window_endpoints (n : ℕ) : (n + 2) / 3 + 2 * n / 3 = n := by omega

theorem window_lower_bound {n : ℕ} (hn : 64 ≤ n) {u : ℕ} (hu : u ∈ window n) : 22 ≤ u := by
  simp only [window, mem_Icc] at hu
  omega

theorem window_upper_le {n : ℕ} (hn : 64 ≤ n) {u : ℕ} (hu : u ∈ window n) : u ≤ n := by
  simp only [window, mem_Icc] at hu
  have h3 : 2 * n / 3 ≤ n := by omega
  omega

theorem window_sub_lower_bound {n : ℕ} (hn : 64 ≤ n) {u : ℕ} (hu : u ∈ window n) :
    22 ≤ n - u := by
  simp only [window, mem_Icc] at hu
  have hsum : (n + 2) / 3 + 2 * n / 3 = n := window_endpoints n
  omega

/-- The window is invariant under the involution `u ↦ n - u`. -/
theorem window_symm {n : ℕ} (hn : 64 ≤ n) (u : ℕ) : u ∈ window n ↔ n - u ∈ window n := by
  simp only [window, mem_Icc]
  have hsum : (n + 2) / 3 + 2 * n / 3 = n := window_endpoints n
  omega

/-- `u(n-u) ≠ 1` on the window, so `minFac` of it is genuinely prime. -/
theorem window_prod_ne_one {n : ℕ} (hn : 64 ≤ n) {u : ℕ} (hu : u ∈ window n) :
    u * (n - u) ≠ 1 := by
  have h1 := window_lower_bound hn hu
  have h2 := window_sub_lower_bound hn hu
  have h3 : 22 * 22 ≤ u * (n - u) := Nat.mul_le_mul h1 h2
  omega

theorem window_minFac_prime {n : ℕ} (hn : 64 ≤ n) {u : ℕ} (hu : u ∈ window n) :
    (u * (n - u)).minFac.Prime :=
  Nat.minFac_prime (window_prod_ne_one hn hu)

/-- `minFac(u(n-u))` never divides `n` as soon as `u` is coprime to `n`. -/
theorem minFac_not_dvd_n {n : ℕ} (hn : 64 ≤ n) {u : ℕ} (hu : u ∈ window n)
    (hc : u.Coprime n) : ¬ (u * (n - u)).minFac ∣ n := by
  intro hdvd
  have hmP : (u * (n - u)).minFac.Prime := window_minFac_prime hn hu
  have hmul : (u * (n - u)).minFac ∣ u * (n - u) := Nat.minFac_dvd _
  have hle : u ≤ n := window_upper_le hn hu
  have hnotu : ¬ (u * (n - u)).minFac ∣ u := by
    have hcop : Nat.Coprime (u * (n - u)).minFac u :=
      (hc.coprime_dvd_right hdvd).symm
    exact hmP.coprime_iff_not_dvd.mp hcop
  rcases hmP.dvd_mul.mp hmul with h | h
  · exact hnotu h
  · have hsub : (u * (n - u)).minFac ∣ n - (n - u) := Nat.dvd_sub hdvd h
    rw [Nat.sub_sub_self hle] at hsub
    exact hnotu hsub

/-- The involution `u ↦ n-u` preserves the sieve argument `u(n-u)`. -/
theorem window_arg_symm {n : ℕ} (hn : 64 ≤ n) {u : ℕ} (hu : u ∈ window n) :
    (n - u) * (n - (n - u)) = u * (n - u) := by
  rw [Nat.sub_sub_self (window_upper_le hn hu)]
  exact mul_comm _ _

/-! ### 1. The fibres `minFac(u(n-u)) = p` -/

/-- `hitExact n p`: the number of window points whose sieve argument has `p` as *smallest* prime factor. -/
def hitExact (n p : ℕ) : ℕ :=
  ((window n).filter (fun u => u.Coprime n ∧ (u * (n - u)).minFac = p)).card

/-- The branch `p ∣ u` of the fibre. -/
def hitLeft (n p : ℕ) : ℕ :=
  ((window n).filter (fun u => u.Coprime n ∧ p ∣ u ∧ (u * (n - u)).minFac = p)).card

/-- The branch `p ∣ (n-u)` of the fibre. -/
def hitRight (n p : ℕ) : ℕ :=
  ((window n).filter (fun u => u.Coprime n ∧ p ∣ n - u ∧ (u * (n - u)).minFac = p)).card

theorem hitExact_set {n p u : ℕ} :
    u ∈ (window n).filter (fun u => u.Coprime n ∧ (u * (n - u)).minFac = p) ↔
      u ∈ window n ∧ u.Coprime n ∧ (u * (n - u)).minFac = p := by
  simp only [mem_filter]

/-! ### 2. `p ∈ good n z` unpacked -/

theorem prime_of_mem_good {n z p : ℕ} (hp : p ∈ good n z) : p.Prime := by
  simp only [good, primes, mem_filter] at hp
  exact hp.1.2

theorem not_dvd_of_mem_good {n z p : ℕ} (hp : p ∈ good n z) : ¬ p ∣ n := by
  simp only [good, primes, mem_filter] at hp
  exact hp.2

theorem le_of_mem_good {n z p : ℕ} (hp : p ∈ good n z) : p ≤ z := by
  simp only [good, primes, mem_filter, mem_Icc] at hp
  exact hp.1.1.2

theorem mem_good_iff {n z p : ℕ} :
    p ∈ good n z ↔ 2 ≤ p ∧ p ≤ z ∧ p.Prime ∧ ¬ p ∣ n := by
  simp only [good, primes, mem_filter, mem_Icc]
  tauto

/-! ### 3. The fibre splits into the two branches -/

/-- Every fibre point satisfies `p ∣ u` or `p ∣ (n-u)`, and the two branches are disjoint
    because `p ∤ n`. -/
theorem hitExact_eq_left_add_right {n z p : ℕ} (hn : 64 ≤ n) (hp : p ∈ good n z) :
    hitExact n p = hitLeft n p + hitRight n p := by
  classical
  have hpP : p.Prime := prime_of_mem_good hp
  have hpn : ¬ p ∣ n := not_dvd_of_mem_good hp
  have hunion :
      (window n).filter (fun u => u.Coprime n ∧ (u * (n - u)).minFac = p) =
        ((window n).filter (fun u => u.Coprime n ∧ p ∣ u ∧ (u * (n - u)).minFac = p)) ∪
        ((window n).filter (fun u => u.Coprime n ∧ p ∣ n - u ∧ (u * (n - u)).minFac = p)) := by
    ext u
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hw, hc, hm⟩
      have hdvd : p ∣ u * (n - u) := hm ▸ Nat.minFac_dvd _
      rcases hpP.dvd_mul.mp hdvd with h | h
      · exact Or.inl ⟨hw, hc, h, hm⟩
      · exact Or.inr ⟨hw, hc, h, hm⟩
    · rintro (⟨hw, hc, _, hm⟩ | ⟨hw, hc, _, hm⟩)
      · exact ⟨hw, hc, hm⟩
      · exact ⟨hw, hc, hm⟩
  have hdisj :
      Disjoint ((window n).filter (fun u => u.Coprime n ∧ p ∣ u ∧ (u * (n - u)).minFac = p))
        ((window n).filter (fun u => u.Coprime n ∧ p ∣ n - u ∧ (u * (n - u)).minFac = p)) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [mem_filter] at hu1 hu2
    obtain ⟨hw, _, hd1, _⟩ := hu1
    obtain ⟨_, _, hd2, _⟩ := hu2
    have hle : u ≤ n := window_upper_le hn hw
    have hsum : p ∣ u + (n - u) := Nat.dvd_add hd1 hd2
    rw [Nat.add_sub_cancel' hle] at hsum
    exact hpn hsum
  unfold hitExact hitLeft hitRight
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- The involution `u ↦ n-u` exchanges the two branches, so they have equal size. -/
theorem hitLeft_eq_hitRight {n p : ℕ} (hn : 64 ≤ n) : hitLeft n p = hitRight n p := by
  classical
  unfold hitLeft hitRight
  refine Finset.card_bij (fun u _ => n - u) ?_ ?_ ?_
  · intro u hu
    simp only [mem_filter] at hu ⊢
    obtain ⟨hw, hc, hd, hm⟩ := hu
    have hle : u ≤ n := window_upper_le hn hw
    refine ⟨(window_symm hn u).mp hw, (Nat.coprime_self_sub_left hle).mpr hc, ?_, ?_⟩
    · rw [Nat.sub_sub_self hle]; exact hd
    · rw [Nat.sub_sub_self hle, mul_comm (n - u) u]; exact hm
  · intro u1 hu1 u2 hu2 heq
    have h1 : u1 ≤ n := window_upper_le hn (mem_filter.mp hu1).1
    have h2 : u2 ≤ n := window_upper_le hn (mem_filter.mp hu2).1
    have h3 : n - (n - u1) = n - (n - u2) := by rw [heq]
    rwa [Nat.sub_sub_self h1, Nat.sub_sub_self h2] at h3
  · intro u hu
    simp only [mem_filter] at hu
    obtain ⟨hw, hc, hd, hm⟩ := hu
    have hle : u ≤ n := window_upper_le hn hw
    refine ⟨n - u, ?_, Nat.sub_sub_self hle⟩
    simp only [mem_filter]
    refine ⟨(window_symm hn u).mp hw, (Nat.coprime_self_sub_left hle).mpr hc, hd, ?_⟩
    rw [Nat.sub_sub_self hle, mul_comm (n - u) u]; exact hm

/-- The fibre count is twice the single-branch count. -/
theorem hitExact_eq_two_mul_left {n z p : ℕ} (hn : 64 ≤ n) (hp : p ∈ good n z) :
    hitExact n p = 2 * hitLeft n p := by
  rw [hitExact_eq_left_add_right hn hp, hitLeft_eq_hitRight hn]
  omega

/-! ### 4. Buchstab's identity -/

/-- **Buchstab decomposition.** For `z₀ ≤ z`, the survivors at level `z` are the survivors at
level `z₀` minus the points whose smallest prime factor of `u(n-u)` lies in `(z₀, z]`. -/
theorem sift_buchstab {n z z₀ : ℕ} (hn : 64 ≤ n) (h : z₀ ≤ z) :
    sift n z = sift n z₀ - ∑ p ∈ (good n z) \ (good n z₀), hitExact n p := by
  classical
  have hsub : (window n).filter (fun u => u.Coprime n ∧ z < (u * (n - u)).minFac) ⊆
      (window n).filter (fun u => u.Coprime n ∧ z₀ < (u * (n - u)).minFac) := by
    intro u hu
    simp only [mem_filter] at hu ⊢
    exact ⟨hu.1, hu.2.1, lt_of_le_of_lt h hu.2.2⟩
  have hupper :
      (window n).filter (fun u => u.Coprime n ∧ z₀ < (u * (n - u)).minFac) \
        (window n).filter (fun u => u.Coprime n ∧ z < (u * (n - u)).minFac) =
      ((good n z) \ (good n z₀)).biUnion
        (fun p => (window n).filter (fun u => u.Coprime n ∧ (u * (n - u)).minFac = p)) := by
    ext u
    constructor
    · intro hu
      obtain ⟨hub, hus⟩ := mem_sdiff.mp hu
      obtain ⟨hw, hc, hlt⟩ := mem_filter.mp hub
      have hmle : (u * (n - u)).minFac ≤ z := by
        by_contra hcon
        exact hus (mem_filter.mpr ⟨hw, hc, not_le.mp hcon⟩)
      refine mem_biUnion.mpr ⟨(u * (n - u)).minFac, ?_, ?_⟩
      · refine mem_sdiff.mpr ⟨?_, ?_⟩
        · rw [mem_good_iff]
          exact ⟨(window_minFac_prime hn hw).two_le, hmle, window_minFac_prime hn hw,
            minFac_not_dvd_n hn hw hc⟩
        · intro hcon
          rw [mem_good_iff] at hcon
          omega
      · exact mem_filter.mpr ⟨hw, hc, rfl⟩
    · intro hu
      obtain ⟨p, hpS, hup⟩ := mem_biUnion.mp hu
      obtain ⟨hw, hc, hmp⟩ := mem_filter.mp hup
      obtain ⟨hpg, hpz⟩ := mem_sdiff.mp hpS
      rw [mem_good_iff] at hpg hpz
      obtain ⟨-, hple, hpP, hpn⟩ := hpg
      have hpgt : z₀ < p := by
        by_contra hcon
        exact hpz ⟨hpP.two_le, not_lt.mp hcon, hpP, hpn⟩
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hw, hc, ?_⟩, ?_⟩
      · rw [hmp]; exact hpgt
      · intro hcon
        rw [mem_filter] at hcon
        rw [hmp] at hcon
        omega
  have hdisj : ∀ p ∈ (good n z) \ (good n z₀), ∀ p' ∈ (good n z) \ (good n z₀), p ≠ p' →
      Disjoint ((window n).filter (fun u => u.Coprime n ∧ (u * (n - u)).minFac = p))
        ((window n).filter (fun u => u.Coprime n ∧ (u * (n - u)).minFac = p')) := by
    intro p _ p' _ hne
    rw [Finset.disjoint_left]
    intro u hu hu'
    simp only [mem_filter] at hu hu'
    omega
  have hcard := Finset.card_biUnion hdisj
  have hsdiff : ((window n).filter (fun u => u.Coprime n ∧ z₀ < (u * (n - u)).minFac) \
      (window n).filter (fun u => u.Coprime n ∧ z < (u * (n - u)).minFac)).card
      = ∑ p ∈ (good n z) \ (good n z₀), hitExact n p := by
    rw [hupper, hcard]
    simp only [hitExact]
  have hsplit : ((window n).filter (fun u => u.Coprime n ∧ z₀ < (u * (n - u)).minFac)).card
      = ((window n).filter (fun u => u.Coprime n ∧ z < (u * (n - u)).minFac)).card
        + (∑ p ∈ (good n z) \ (good n z₀), hitExact n p) := by
    have h1 : ((window n).filter (fun u => u.Coprime n ∧ z₀ < (u * (n - u)).minFac) \
        (window n).filter (fun u => u.Coprime n ∧ z < (u * (n - u)).minFac)).card
        = ((window n).filter (fun u => u.Coprime n ∧ z₀ < (u * (n - u)).minFac)).card
          - ((window n).filter (fun u => u.Coprime n ∧ z < (u * (n - u)).minFac)).card :=
      Finset.card_sdiff_of_subset hsub
    have h2 := Finset.card_le_card hsub
    omega
  show ((window n).filter (fun u => u.Coprime n ∧ z < (u * (n - u)).minFac)).card
      = ((window n).filter (fun u => u.Coprime n ∧ z₀ < (u * (n - u)).minFac)).card
        - ∑ p ∈ (good n z) \ (good n z₀), hitExact n p
  omega

end FareyBrun
