import Mathlib

/-!
# M0 — semiprime box switch: geometry and weight skeleton

Self-contained skeleton for a two-layer upper bound sieve for the three-almost-prime
count in the central fifth-rough Goldbach problem. Only `Mathlib` is required.

Contents:

* box geometry (`boxDelta`, `boxL`, `boxJ`, `boxU`, `boxM`) and the two convolution
  helpers `primeInd`, `convSeq`;
* the sieving primorial `sievingPrimes` / `primorial` with its basic API;
* `boxLower` — the lower edge of the smallest-factor box, raised above the fifth
  root of the target so that every prime in a box is coprime to the primorial;
* `pairWeight` — the indicator of a product of two primes `b * c` with `b` in the
  box and `b < c`, inside the reflected central window;
* `pairBoxWeight` — the two-layer convolution of `pairWeight` with the prime
  indicator of the box;
* `reflectedSieve` — the Mathlib `BoundingSieve` on the reflected window, valid for
  an arbitrary nonnegative weight (same candidate set, different weight);
* `pairBoxMass` — the total mass of one box, with its product expansion.

Everything here is unconditional. The geometry mirrors, line for line, the verified
module `Conjectures.Cuts.Taske724d7d203de1af512de02c5` (declarations `z`, `root`,
`TSw_delta`, `TSw_L`, `TSw_J`, `TSw_U`, `TSw_M`, `primeInd`, `convSeq` around lines
13559 to 13582 of that module) and the primorial mirrors
`Conjectures.Goldbach.RoughFifthMass` (`sievingPrimes`, `primorial`,
`progressionDensity`, `centralSieve` around lines 44260 and 44520). Keeping local
copies makes this file a standalone asset: it compiles against `Mathlib` alone.
-/

open Finset
open scoped BigOperators

namespace Conjectures.Goldbach.PairSwitch

/-! ### 1. Box geometry -/

/-- Upper edge of the box grid: the third root of the target. -/
noncomputable def boxRoot (x : ℕ) : ℕ := ⌊(x : ℝ) ^ (1 / 3 : ℝ)⌋₊

/-- Lower edge of the box grid: the eighth root of the target. -/
noncomputable def boxZ (x : ℕ) : ℕ := ⌈(x : ℝ) ^ (1 / 8 : ℝ)⌉₊

/-- Geometric mesh size of the box grid. -/
noncomputable def boxDelta (x : ℕ) : ℝ := (Real.log (x : ℝ)) ^ (-(20 : ℝ))

/-- Left edge of box `j`. -/
noncomputable def boxL (x j : ℕ) : ℕ := ⌈(boxZ x : ℝ) * (1 + boxDelta x) ^ j⌉₊

/-- Number of boxes. -/
noncomputable def boxJ (x : ℕ) : ℕ :=
  ⌈(Real.log ((boxRoot x : ℝ) + 1) - Real.log (boxZ x : ℝ)) / Real.log (1 + boxDelta x)⌉₊ + 1

/-- Right edge of box `j` (capped at the third root of the target). -/
noncomputable def boxU (x j : ℕ) : ℕ := min (boxL x (j + 1) - 1) (boxRoot x)

/-- Upper bound for the cofactor in box `j`. -/
noncomputable def boxM (x j : ℕ) : ℕ := ⌊(x : ℝ) / (boxU x j : ℝ)⌋₊

/-- Indicator of the primes of the interval `[L, U]`. -/
noncomputable def primeInd (L U : ℕ) : ℕ → ℝ := fun n => if L ≤ n ∧ n ≤ U ∧ n.Prime then 1 else 0

/-- Convolution of two weights over the box `[1, M] × [1, N]`. -/
noncomputable def convSeq (α β : ℕ → ℝ) (M N n : ℕ) : ℝ :=
  ∑ m ∈ Icc 1 M, ∑ k ∈ Icc 1 N, if m * k = n then α m * β k else 0

lemma fifthRootIdentity (N : ℕ) : ((N : ℝ) ^ (1 / 5 : ℝ)) ^ 5 = (N : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
  norm_num

/-- The lower edge of a smallest-factor box, raised above the fifth root of the target. -/
noncomputable def boxLower (N j : ℕ) : ℕ :=
  max (boxL N j) (⌊(N : ℝ) ^ (1 / 5 : ℝ)⌋₊ + 1)

lemma fifthRoot_lt_boxLower (N j : ℕ) : (N : ℝ) ^ (1 / 5 : ℝ) < (boxLower N j : ℝ) := by
  have h := Nat.lt_floor_add_one ((N : ℝ) ^ (1 / 5 : ℝ))
  have hle : (⌊(N : ℝ) ^ (1 / 5 : ℝ)⌋₊ + 1 : ℕ) ≤ boxLower N j := le_max_right _ _
  have hcast : ((⌊(N : ℝ) ^ (1 / 5 : ℝ)⌋₊ : ℕ) : ℝ) + 1 ≤ (boxLower N j : ℝ) := by
    have h1 : ((⌊(N : ℝ) ^ (1 / 5 : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ (boxLower N j : ℝ) := by exact_mod_cast hle
    push_cast at h1
    linarith
  linarith

lemma boxL_le_boxLower (N j : ℕ) : boxL N j ≤ boxLower N j := le_max_left _ _

/-! ### 2. The sieving primorial -/

/-- Primes that are used for sifting: those whose fifth power does not exceed the
target and that do not divide the (even) target. -/
def sievingPrimes (N : ℕ) : Finset ℕ := (range (N + 1)).filter fun q => q.Prime ∧ q ^ 5 ≤ N ∧ ¬q ∣ N

/-- Product of the sieving primes. -/
def primorial (N : ℕ) : ℕ := ∏ q ∈ sievingPrimes N, q

lemma primorial_squarefree (N : ℕ) : Squarefree (primorial N) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
      (mem_filter.mp hp).2.1 (mem_filter.mp hq).2.1).mpr hpq)
  · intro p hp
    exact (mem_filter.mp hp).2.1.squarefree

lemma primorial_factors (N : ℕ) : (primorial N).primeFactors = sievingPrimes N := by
  ext q
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hd, _⟩
    obtain ⟨p, hmem, hdiv⟩ := (hp.prime.dvd_finsetProd_iff id).mp hd
    have heq := (Nat.prime_dvd_prime_iff_eq hp (mem_filter.mp hmem).2.1).mp hdiv
    simpa [heq] using hmem
  · intro hq
    exact ⟨(mem_filter.mp hq).2.1, Finset.dvd_prod_of_mem _ hq,
      (primorial_squarefree N).ne_zero⟩

/-- A prime above the fifth root of the target is coprime to the primorial. -/
theorem prime_coprime_primorial {N p : ℕ} (hp : p.Prime) (h : N < p ^ 5) :
    p.Coprime (primorial N) := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have hm : p ∈ (primorial N).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hd, (primorial_squarefree N).ne_zero⟩
  rw [primorial_factors] at hm
  exact (not_le_of_gt h) (mem_filter.mp hm).2.2.1

/-- Every prime in a box is coprime to the primorial. -/
theorem box_prime_coprime_primorial {N j p : ℕ} (hp : p.Prime) (hle : boxLower N j ≤ p) :
    p.Coprime (primorial N) := by
  apply prime_coprime_primorial hp
  have h1 : (N : ℝ) ^ (1 / 5 : ℝ) < (p : ℝ) :=
    (fifthRoot_lt_boxLower N j).trans_le (by exact_mod_cast hle)
  have hpow : ((N : ℝ) ^ (1 / 5 : ℝ)) ^ 5 < (p : ℝ) ^ 5 :=
    pow_lt_pow_left₀ h1 (Real.rpow_nonneg (Nat.cast_nonneg N) _) (by norm_num : (5 : ℕ) ≠ 0)
  rw [fifthRootIdentity] at hpow
  exact_mod_cast hpow

/-- Multiplicative local density of the progression sieve. -/
noncomputable def progressionDensity : ArithmeticFunction ℝ :=
  ⟨fun d => ((d.totient : ℝ))⁻¹, by simp⟩

lemma progressionDensity_mult : progressionDensity.IsMultiplicative := by
  constructor
  · simp [progressionDensity]
  · intro m n h
    change ((Nat.totient (m * n) : ℝ))⁻¹ = ((m.totient : ℝ))⁻¹ * ((n.totient : ℝ))⁻¹
    rw [Nat.totient_mul h, Nat.cast_mul, mul_inv_rev, mul_comm]

lemma progressionDensity_prime {q : ℕ} (hp : q.Prime) :
    progressionDensity q = 1 / ((q : ℝ) - 1) := by
  change ((q.totient : ℝ))⁻¹ = _
  rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one, one_div]

lemma progressionDensity_pos {q : ℕ} (hq : 2 ≤ q) : 0 < progressionDensity q := by
  have hq' : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [show progressionDensity q = ((q.totient : ℝ))⁻¹ from rfl]
  have : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  positivity

lemma progressionDensity_lt_one {N q : ℕ} (he : Even N) (hq : q.Prime) (hd : q ∣ primorial N) :
    progressionDensity q < 1 := by
  have hmem : q ∈ sievingPrimes N := by
    rw [← primorial_factors]
    exact Nat.mem_primeFactors.mpr ⟨hq, hd, (primorial_squarefree N).ne_zero⟩
  have hne : q ≠ 2 := fun e => (mem_filter.mp hmem).2.2.2 (e ▸ even_iff_two_dvd.mp he)
  have h3 : (3 : ℝ) ≤ (q : ℝ) := by
    have h2q : 2 ≤ q := hq.two_le
    have : 3 ≤ q := by omega
    exact_mod_cast this
  rw [progressionDensity_prime hq]
  exact (div_lt_one (by linarith)).mpr (by linarith)

/-! ### 3. The semiprime weight -/

/-- The weight of a two-prime product `m = b * c` with `b` in the box of index `j`,
`b < c`, inside the reflected central window. -/
noncomputable def pairWeight (N j m : ℕ) : ℝ := by
  classical
  exact if m ≤ boxM N j ∧ N < 3 * boxU N j * m ∧ 3 * boxL N j * m < 2 * N ∧
    m.Coprime (primorial N) ∧
    ∃ b c : ℕ, b.Prime ∧ c.Prime ∧ boxLower N j ≤ b ∧ b < c ∧ b * c = m then 1 else 0

theorem pairWeight_nonneg (N j m : ℕ) : 0 ≤ pairWeight N j m := by
  unfold pairWeight
  split_ifs <;> norm_num

theorem pairWeight_le_one (N j m : ℕ) : pairWeight N j m ≤ 1 := by
  unfold pairWeight
  split_ifs <;> norm_num

theorem pairWeight_eq_one_iff (N j m : ℕ) :
    pairWeight N j m = 1 ↔
      m ≤ boxM N j ∧ N < 3 * boxU N j * m ∧ 3 * boxL N j * m < 2 * N ∧
        m.Coprime (primorial N) ∧
        ∃ b c : ℕ, b.Prime ∧ c.Prime ∧ boxLower N j ≤ b ∧ b < c ∧ b * c = m := by
  unfold pairWeight
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun h1 => absurd h1 (by norm_num), fun h1 => absurd h1 h⟩

/-- Unpacking a nonzero semiprime weight. -/
theorem pairWeight_spec {N j m : ℕ} (h : pairWeight N j m = 1) :
    m ≤ boxM N j ∧ N < 3 * boxU N j * m ∧ 3 * boxL N j * m < 2 * N ∧
      m.Coprime (primorial N) ∧
      ∃ b c : ℕ, b.Prime ∧ c.Prime ∧ boxLower N j ≤ b ∧ b < c ∧ b * c = m :=
  (pairWeight_eq_one_iff N j m).mp h

theorem pairWeight_zero_of_lt {N j m : ℕ} (h : boxM N j < m) : pairWeight N j m = 0 := by
  unfold pairWeight
  split_ifs with hh
  · omega
  · rfl

/-! ### 4. The two-layer box weight -/

/-- Convolution of the semiprime weight with the prime indicator of the box. -/
noncomputable abbrev pairBoxWeight (N j : ℕ) : ℕ → ℝ :=
  convSeq (pairWeight N j) (primeInd (boxLower N j) (boxU N j)) (boxM N j) (boxU N j)

theorem primeInd_nonneg (L U k : ℕ) : 0 ≤ primeInd L U k := by
  unfold primeInd
  split_ifs <;> norm_num

theorem primeInd_le_one (L U k : ℕ) : primeInd L U k ≤ 1 := by
  unfold primeInd
  split_ifs <;> norm_num

theorem primeInd_eq_one_iff (L U k : ℕ) : primeInd L U k = 1 ↔ L ≤ k ∧ k ≤ U ∧ k.Prime := by
  unfold primeInd
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun h1 => absurd h1 (by norm_num), fun h1 => absurd h1 h⟩

theorem pairBoxWeight_nonneg (N j n : ℕ) : 0 ≤ pairBoxWeight N j n := by
  unfold pairBoxWeight convSeq
  refine Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun k _ => ?_
  split_ifs with h
  · exact mul_nonneg (pairWeight_nonneg N j m) (primeInd_nonneg _ _ _)
  · exact le_rfl

theorem primeInd_eq_zero_or_one (L U k : ℕ) : primeInd L U k = 0 ∨ primeInd L U k = 1 := by
  unfold primeInd
  split_ifs <;> simp

theorem pairWeight_eq_zero_or_one (N j m : ℕ) : pairWeight N j m = 0 ∨ pairWeight N j m = 1 := by
  unfold pairWeight
  split_ifs <;> simp

/-- A prime indicator is either zero or one. -/
theorem primeInd_eq_one_of_ne_zero {L U k : ℕ} (h : primeInd L U k ≠ 0) : primeInd L U k = 1 := by
  rcases primeInd_eq_zero_or_one L U k with h0 | h1
  · exact absurd h0 h
  · exact h1

/-- The semiprime weight is either zero or one. -/
theorem pairWeight_eq_one_of_ne_zero {N j m : ℕ} (h : pairWeight N j m ≠ 0) :
    pairWeight N j m = 1 := by
  rcases pairWeight_eq_zero_or_one N j m with h0 | h1
  · exact absurd h0 h
  · exact h1

/-- Every element of the support of the two-layer weight is coprime to the primorial. -/
theorem pairBoxWeight_unit {N j n : ℕ} (h : pairBoxWeight N j n ≠ 0) :
    n.Coprime (primorial N) := by
  by_contra hc
  apply h
  unfold pairBoxWeight convSeq
  refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun k hk => ?_
  by_cases heq : m * k = n
  · rw [if_pos heq]
    by_cases hw : pairWeight N j m = 0
    · rw [hw, zero_mul]
    · have hw1 : pairWeight N j m = 1 := pairWeight_eq_one_of_ne_zero hw
      have hbeta : primeInd (boxLower N j) (boxU N j) k = 0 := by
        by_contra hb0
        have hb1 : primeInd (boxLower N j) (boxU N j) k = 1 := primeInd_eq_one_of_ne_zero hb0
        obtain ⟨hk1, hk2, hkp⟩ := (primeInd_eq_one_iff _ _ _).mp hb1
        obtain ⟨-, -, -, hmcop, -⟩ := pairWeight_spec hw1
        have hkcop : k.Coprime (primorial N) := box_prime_coprime_primorial hkp hk1
        have hmul : (m * k).Coprime (primorial N) :=
          (Nat.coprime_mul_iff_left).mpr ⟨hmcop, hkcop⟩
        exact hc (heq ▸ hmul)
      rw [hbeta, mul_zero]
  · rw [if_neg heq]

/-! ### 5. The reflected sieve: same candidate set, arbitrary weight -/

/-- The Mathlib `BoundingSieve` on the reflected window `{N - n : n ∈ Icc 1 X}`,
carrying an arbitrary nonnegative weight. -/
noncomputable def reflectedSieve (N X : ℕ) (he : Even N) (w : ℕ → ℝ)
    (hw : ∀ n, 0 ≤ w n) : BoundingSieve where
  support := (Icc 1 X).image (fun n => N - n)
  prodPrimes := primorial N
  prodPrimes_squarefree := primorial_squarefree N
  weights := fun p => w (N - p)
  weights_nonneg := fun p => hw (N - p)
  totalMass := ∑ n ∈ Icc 1 X, w n
  nu := progressionDensity
  nu_mult := progressionDensity_mult
  nu_pos_of_prime p hp _ := progressionDensity_pos hp.two_le
  nu_lt_one_of_prime p hp hd := progressionDensity_lt_one he hp hd

theorem reflectionInj {N X : ℕ} (hX : X ≤ N) :
    Set.InjOn (fun n : ℕ => N - n) (Icc 1 X : Finset ℕ) := by
  intro a ha b hb h
  have ha' := (mem_Icc.mp ha).2
  have hb' := (mem_Icc.mp hb).2
  change N - a = N - b at h
  omega

/-- The remainder of the reflected sieve is a discrepancy of the weight in progressions. -/
theorem reflectedRem {N X : ℕ} (he : Even N) (hX : X ≤ N) (d : ℕ)
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) :
    (reflectedSieve N X he w hw).rem d =
      (∑ n ∈ (Icc 1 X).filter (fun n => Nat.ModEq d n N), w n) -
        (1 / (d.totient : ℝ)) * ∑ n ∈ Icc 1 X, w n := by
  change (∑ p ∈ (Icc 1 X).image (fun n => N - n), if d ∣ p then w (N - p) else 0) -
    (d.totient : ℝ)⁻¹ * _ = _
  rw [sum_image (reflectionInj hX), sum_filter, one_div]
  congr 1
  apply sum_congr rfl
  intro n hn
  have hnN := (mem_Icc.mp hn).2.trans hX
  simp only [Nat.sub_sub_self hnN, Nat.modEq_iff_dvd' hnN]

theorem reflectedSieve_totalMass {N X : ℕ} (he : Even N) (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) :
    (reflectedSieve N X he w hw).totalMass = ∑ n ∈ Icc 1 X, w n := rfl

/-- The sifted sum of the reflected sieve, unfolded over the window. -/
theorem reflectedSieve_siftedSum {N X : ℕ} (he : Even N) (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (hX : X ≤ N) :
    (reflectedSieve N X he w hw).siftedSum =
      ∑ n ∈ Icc 1 X, if Nat.Coprime (primorial N) (N - n) then w n else 0 := by
  change (∑ p ∈ (Icc 1 X).image (fun n => N - n),
      if Nat.Coprime (primorial N) p then w (N - p) else 0) = _
  rw [sum_image (reflectionInj hX)]
  apply sum_congr rfl
  intro n hn
  have hnN := (mem_Icc.mp hn).2.trans hX
  simp only [Nat.sub_sub_self hnN]

/-! ### 6. The sieve attached to a box -/

/-- The sieve of box `j`, carrying the two-layer semiprime weight. -/
noncomputable def pairSieve (N j : ℕ) (he : Even N) : BoundingSieve :=
  reflectedSieve N (boxM N j * boxU N j) he (pairBoxWeight N j) (pairBoxWeight_nonneg N j)

theorem pairSieve_totalMass (N j : ℕ) (he : Even N) :
    (pairSieve N j he).totalMass = ∑ n ∈ Icc 1 (boxM N j * boxU N j), pairBoxWeight N j n := rfl

/-- The sifted sum of a box never exceeds its total mass. -/
theorem pairSieve_siftedSum_le_totalMass (N j : ℕ) (he : Even N)
    (hX : boxM N j * boxU N j ≤ N) :
    (pairSieve N j he).siftedSum ≤ (pairSieve N j he).totalMass := by
  rw [pairSieve_totalMass]
  unfold pairSieve
  rw [reflectedSieve_siftedSum (X := boxM N j * boxU N j) he (pairBoxWeight N j)
    (pairBoxWeight_nonneg N j) hX]
  refine Finset.sum_le_sum fun n _ => ?_
  split_ifs with h
  · exact le_rfl
  · exact pairBoxWeight_nonneg N j n

/-! ### 7. Box mass and its product expansion -/

/-- Total mass of box `j`. -/
noncomputable def pairBoxMass (N j : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 (boxM N j * boxU N j), pairBoxWeight N j n

/-- The mass expands as a sum over pairs of a semiprime factor and a prime of the box. -/
theorem pairBoxExpansion (N j : ℕ) :
    ∑ n ∈ Icc 1 (boxM N j * boxU N j), pairBoxWeight N j n =
      ∑ p ∈ (Icc 1 (boxM N j) ×ˢ Icc 1 (boxU N j)),
        pairWeight N j p.1 * primeInd (boxLower N j) (boxU N j) p.2 := by
  calc ∑ n ∈ Icc 1 (boxM N j * boxU N j), pairBoxWeight N j n
      = ∑ n ∈ Icc 1 (boxM N j * boxU N j),
          ∑ p ∈ (Icc 1 (boxM N j) ×ˢ Icc 1 (boxU N j)),
            if p.1 * p.2 = n then pairWeight N j p.1 * primeInd (boxLower N j) (boxU N j) p.2
            else 0 := by
        refine Finset.sum_congr rfl fun n _ => ?_
        unfold pairBoxWeight convSeq
        rw [Finset.sum_product]
    _ = ∑ p ∈ (Icc 1 (boxM N j) ×ˢ Icc 1 (boxU N j)),
          ∑ n ∈ Icc 1 (boxM N j * boxU N j),
            if p.1 * p.2 = n then pairWeight N j p.1 * primeInd (boxLower N j) (boxU N j) p.2
            else 0 :=
        Finset.sum_comm
    _ = ∑ p ∈ (Icc 1 (boxM N j) ×ˢ Icc 1 (boxU N j)),
          pairWeight N j p.1 * primeInd (boxLower N j) (boxU N j) p.2 := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hm := (Finset.mem_product.mp hp).1
        have hk := (Finset.mem_product.mp hp).2
        have hm1 := (Finset.mem_Icc.mp hm).1
        have hk1 := (Finset.mem_Icc.mp hk).1
        have hmem : p.1 * p.2 ∈ Icc 1 (boxM N j * boxU N j) :=
          Finset.mem_Icc.mpr ⟨by calc 1 = 1 * 1 := rfl
              _ ≤ p.1 * p.2 := Nat.mul_le_mul hm1 hk1,
            Nat.mul_le_mul (Finset.mem_Icc.mp hm).2 (Finset.mem_Icc.mp hk).2⟩
        rw [Finset.sum_eq_single (p.1 * p.2)]
        · rw [if_pos rfl]
        · intro n _ hn
          rw [if_neg (Ne.symm hn)]
        · intro h
          exact absurd hmem h

/-- Closed form of the box mass: semiprime count times prime count in the box. -/
theorem pairBoxMass_eq_card_mul_card (N j : ℕ) :
    pairBoxMass N j =
      (∑ m ∈ Icc 1 (boxM N j), pairWeight N j m) *
        ∑ k ∈ Icc 1 (boxU N j), primeInd (boxLower N j) (boxU N j) k := by
  unfold pairBoxMass
  rw [pairBoxExpansion, Finset.sum_product, ← Finset.sum_mul_sum]

end Conjectures.Goldbach.PairSwitch
