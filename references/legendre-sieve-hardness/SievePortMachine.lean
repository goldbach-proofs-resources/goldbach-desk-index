/-
  Sieve-port machine for the `legendre` Richert / rough program.

  This file formalises, from Mathlib only, the *assembly* half of the blue-sieve
  program: it proves that the four frozen lemmas

    * `L-legendre-richert-weight-floor`     (W n ≥ 4n/(3 log n))
    * `L-legendre-richert-small-factor-cap` (C_small n ≤ 3n/(8 log n))
    * `L-legendre-richert-large-factor-cap` (C_large n ≤ 7n/(8 log n))

  together force a *quantitative* Legendre statement: every square window
  `(n^2, n^2+2n]` contains at least `n/(12 log n)` primes.  Concretely we prove

    `W n ≤ π(window n) + C_small n + C_large n`

  by an exact decomposition of the Richert weight: primes contribute `1`, the
  `Ω = 2` semiprimes contribute exactly `log(minFac)/log(y)` (their weighted sum
  is `C_small + C_large`), and every `Ω ≥ 3` element contributes `≤ 0`.

  The analytic inputs (the two caps and the floor) are exactly the frozen task
  statements; they are *not* proved here.
-/
import Mathlib

open scoped BigOperators
open Finset

namespace SievePort

noncomputable section

/-! ## Definitions, verbatim from the frozen statements -/

/-- `y = sqrt (n^2 + 2n)`, the marking height. -/
def y (n : ℕ) : ℝ := Real.sqrt ((n ^ 2 + 2 * n : ℕ) : ℝ)

/-- The square window `(n^2, n^2 + 2n]`. -/
def window (n : ℕ) : Finset ℕ := Finset.Ioc (n ^ 2) (n ^ 2 + 2 * n)

/-- The `n^(1/4)`-rough part of the window. -/
def rough (n : ℕ) : Finset ℕ := (window n).filter (fun m => n ≤ m.minFac ^ 4)

/-- Richert's logarithmic weight, with multiplicity. -/
def weight (n m : ℕ) : ℝ :=
  1 - ∑ q ∈ (Nat.primeFactors m).filter (fun q : ℕ => (q : ℝ) < y n),
      (Nat.factorization m q : ℝ) * (1 - Real.log q / Real.log (y n))

/-- The frozen Richert sum. -/
def W (n : ℕ) : ℝ := ∑ m ∈ rough n, weight n m

/-- The primes of the window. -/
def primeWindow (n : ℕ) : Finset ℕ := (window n).filter Nat.Prime

/-- The semiprime weight attached to a smaller factor `q` (the pair sum). -/
def pairWeight (n q : ℕ) : ℝ := Real.log q / Real.log (y n)

/-- For each admissible `q`, the primes `r` with `q * r` in the window. -/
def cofactorPrimes (n q : ℕ) : Finset ℕ :=
  (Finset.Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q)).filter Nat.Prime

/-- The `q`-part of the small factor cap. -/
def smallQ (n : ℕ) : Finset ℕ :=
  (Finset.Icc 2 n).filter (fun q => q.Prime ∧ n ≤ q ^ 4 ∧ q ^ 2 ≤ n)

/-- The `q`-part of the large factor cap. -/
def largeQ (n : ℕ) : Finset ℕ :=
  (Finset.Icc 2 n).filter (fun q => q.Prime ∧ n ≤ q ^ 4 ∧ n < q ^ 2)

/-- Frozen `C` of `L-legendre-richert-small-factor-cap`. -/
def Csmall (n : ℕ) : ℝ :=
  ∑ q ∈ smallQ n, pairWeight n q * ((cofactorPrimes n q).card : ℝ)

/-- Frozen `C` of `L-legendre-richert-large-factor-cap`. -/
def Clarge (n : ℕ) : ℝ :=
  ∑ q ∈ largeQ n, pairWeight n q * ((cofactorPrimes n q).card : ℝ)

/-! ## The four frozen statements, locked by `rfl` -/

/-- `L-legendre-richert-weight-floor`, verbatim. -/
def FrozenWeightFloor : Prop :=
  let W (n : ℕ) : ℝ :=
    let y := Real.sqrt ((n ^ 2 + 2 * n : ℕ) : ℝ)
    ∑ m ∈ (Finset.Ioc (n ^ 2) (n ^ 2 + 2 * n)).filter (fun m => n ≤ m.minFac ^ 4),
      (1 - ∑ q ∈ (Nat.primeFactors m).filter (fun (q : ℕ) => (q : ℝ) < y),
        (Nat.factorization m q : ℝ) * (1 - Real.log q / Real.log y))
  ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N, (4 / 3 : ℝ) * n / Real.log n ≤ W n

/-- `L-legendre-richert-small-factor-cap`, verbatim. -/
def FrozenSmallCap : Prop :=
  let C (n : ℕ) : ℝ :=
    let y := Real.sqrt ((n ^ 2 + 2 * n : ℕ) : ℝ)
    ∑ q ∈ (Finset.Icc 2 n).filter (fun q => q.Prime ∧ n ≤ q ^ 4 ∧ q ^ 2 ≤ n),
      (Real.log q / Real.log y) *
        (((Finset.Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q)).filter Nat.Prime).card : ℝ)
  ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N, C n ≤ (3 / 8 : ℝ) * n / Real.log n

/-- `L-legendre-richert-large-factor-cap`, verbatim. -/
def FrozenLargeCap : Prop :=
  let C (n : ℕ) : ℝ :=
    let y := Real.sqrt ((n ^ 2 + 2 * n : ℕ) : ℝ)
    ∑ q ∈ (Finset.Icc 2 n).filter (fun q => q.Prime ∧ n ≤ q ^ 4 ∧ n < q ^ 2),
      (Real.log q / Real.log y) *
        (((Finset.Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q)).filter Nat.Prime).card : ℝ)
  ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N, C n ≤ (7 / 8 : ℝ) * n / Real.log n

/-- The floor statement in local notation. -/
def WeightFloor : Prop :=
  ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N, (4 / 3 : ℝ) * n / Real.log n ≤ W n

/-- The small cap in local notation. -/
def SmallCap : Prop :=
  ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N, Csmall n ≤ (3 / 8 : ℝ) * n / Real.log n

/-- The large cap in local notation. -/
def LargeCap : Prop :=
  ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N, Clarge n ≤ (7 / 8 : ℝ) * n / Real.log n

theorem frozenWeightFloor_eq : FrozenWeightFloor = WeightFloor := rfl

theorem frozenSmallCap_eq : FrozenSmallCap = SmallCap := rfl

theorem frozenLargeCap_eq : FrozenLargeCap = LargeCap := rfl

/-! ## Elementary height and window facts -/

lemma window_mem {n m : ℕ} (hm : m ∈ window n) : n ^ 2 < m ∧ m ≤ n ^ 2 + 2 * n :=
  Finset.mem_Ioc.mp hm

lemma y_sq (n : ℕ) : y n ^ 2 = ((n ^ 2 + 2 * n : ℕ) : ℝ) := by
  rw [y, Real.sq_sqrt]
  positivity

lemma y_pos {n : ℕ} (hn : 1 ≤ n) : 0 < y n := by
  rw [y]
  apply Real.sqrt_pos.mpr
  have : (0 : ℕ) < n ^ 2 + 2 * n := by positivity
  exact_mod_cast this

lemma n_lt_y {n : ℕ} (hn : 1 ≤ n) : (n : ℝ) < y n := by
  have hsq : (n : ℝ) ^ 2 < ((n ^ 2 + 2 * n : ℕ) : ℝ) := by
    have : (n : ℝ) ^ 2 < (n : ℝ) ^ 2 + 2 * n := by
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      linarith
    simpa using this
  calc (n : ℝ) = Real.sqrt ((n : ℝ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    _ < Real.sqrt ((n ^ 2 + 2 * n : ℕ) : ℝ) := by
        apply Real.sqrt_lt_sqrt (by positivity) hsq
    _ = y n := rfl

lemma y_lt_succ (n : ℕ) : y n < (n : ℝ) + 1 := by
  have hsq : ((n ^ 2 + 2 * n : ℕ) : ℝ) < ((n : ℝ) + 1) ^ 2 := by
    push_cast
    nlinarith
  have hnonneg : (0:ℝ) ≤ (n : ℝ) + 1 := by positivity
  calc y n = Real.sqrt (((n ^ 2 + 2 * n : ℕ) : ℝ)) := rfl
    _ < Real.sqrt (((n : ℝ) + 1) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsq
    _ = (n : ℝ) + 1 := Real.sqrt_sq hnonneg

lemma one_lt_y {n : ℕ} (hn : 1 ≤ n) : 1 < y n := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have := n_lt_y hn
  linarith

lemma y_le_of_pow_le {n q : ℕ} (h : q ^ 2 ≤ n ^ 2 + 2 * n) : (q : ℝ) ≤ y n := by
  rw [← Real.sqrt_sq (by positivity : (0:ℝ) ≤ q), y]
  apply Real.sqrt_le_sqrt
  exact_mod_cast h

lemma one_lt_of_mem_window {n m : ℕ} (hn : 1 ≤ n) (hm : m ∈ window n) : 1 < m := by
  have h := window_mem hm
  have hn2 : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn
  omega

lemma window_le_sq {n m : ℕ} (hm : m ∈ window n) : m ≤ y n ^ 2 := by
  rw [y_sq]; exact_mod_cast (window_mem hm).2

lemma window_gt_sq {n m : ℕ} (hm : m ∈ window n) : (n : ℝ) ^ 2 < m := by
  have h := (window_mem hm).1
  exact_mod_cast h





/-! ## The Richert weight in list form -/

lemma list_sum_eq_sum_count (l : List ℕ) (f : ℕ → ℝ) :
    (l.map f).sum = ∑ q ∈ l.toFinset, (l.count q : ℝ) * f q := by
  rw [Finset.sum_list_map_count]
  exact Finset.sum_congr rfl fun q _ => by rw [nsmul_eq_mul]

lemma map_sum_ite (l : List ℕ) (Q : ℕ → Prop) [DecidablePred Q] (f : ℕ → ℝ) :
    (l.map (fun a => if Q a then f a else 0)).sum = List.sum ((l.filter Q).map f) := by
  induction l with
  | nil => simp
  | cons a s ih =>
      by_cases h : Q a <;> simp [h, ih]

lemma weight_eq_list (n m : ℕ) :
    weight n m = 1 - List.sum
      (((Nat.primeFactorsList m).filter (fun a : ℕ => (a : ℝ) < y n)).map
        (fun a : ℕ => 1 - Real.log (a : ℝ) / Real.log (y n))) := by
  unfold weight
  congr 1
  rw [Finset.sum_filter]
  have hto : (Nat.primeFactorsList m).toFinset = Nat.primeFactors m := by
    ext a
    simp
  have hstep : (∑ q ∈ Nat.primeFactors m,
        (if (q : ℝ) < y n then (Nat.factorization m q : ℝ) * (1 - Real.log (q : ℝ) / Real.log (y n)) else 0))
      = ∑ q ∈ (Nat.primeFactorsList m).toFinset,
        (if (q : ℝ) < y n then ((Nat.primeFactorsList m).count q : ℝ) * (1 - Real.log (q : ℝ) / Real.log (y n)) else 0) := by
    rw [hto]
    exact Finset.sum_congr rfl fun q _ => by rw [Nat.primeFactorsList_count_eq]
  rw [hstep]
  have hL : (∑ q ∈ (Nat.primeFactorsList m).toFinset,
        (if (q : ℝ) < y n then ((Nat.primeFactorsList m).count q : ℝ) * (1 - Real.log (q : ℝ) / Real.log (y n)) else 0))
      = ∑ q ∈ (Nat.primeFactorsList m).toFinset,
        ((Nat.primeFactorsList m).count q : ℝ) *
          (if (q : ℝ) < y n then (1 - Real.log (q : ℝ) / Real.log (y n)) else 0) := by
    exact Finset.sum_congr rfl fun q _ => by split <;> simp
  rw [hL]
  conv_lhs => rw [← list_sum_eq_sum_count (Nat.primeFactorsList m)
    (fun a : ℕ => if (a : ℝ) < y n then 1 - Real.log (a : ℝ) / Real.log (y n) else 0)]
  exact map_sum_ite (Nat.primeFactorsList m) (fun a : ℕ => (a : ℝ) < y n)
    (fun a : ℕ => 1 - Real.log (a : ℝ) / Real.log (y n))

/-! ## The logarithmic identity `log m = sum v_q log q` -/

lemma log_eq_sum_factorization {m : ℕ} (hm : m ≠ 0) :
    Real.log (m : ℝ) =
      ∑ q ∈ Nat.primeFactors m, (Nat.factorization m q : ℝ) * Real.log (q : ℝ) := by
  have hprod : (m : ℝ) = ∏ q ∈ Nat.primeFactors m, (q : ℝ) ^ (Nat.factorization m q) := by
    have h := Nat.prod_factorization_pow_eq_self hm
    conv_lhs => rw [← h]
    simp only [Finsupp.prod, Nat.support_factorization, Nat.cast_prod, Nat.cast_pow]
  rw [hprod, Real.log_prod]
  · exact Finset.sum_congr rfl fun q _ => by rw [Real.log_pow]
  · intro q hq
    have hq0 : (0 : ℝ) < (q : ℝ) := by
      have := Nat.pos_of_mem_primeFactors hq
      exact_mod_cast this
    exact pow_ne_zero _ hq0.ne'






lemma length_eq_sum_factorization (m : ℕ) :
    (m.primeFactorsList.length : ℝ) =
      ∑ q ∈ Nat.primeFactors m, (Nat.factorization m q : ℝ) := by
  have h := ArithmeticFunction.cardFactors_eq_sum_factorization (n := m)
  rw [ArithmeticFunction.cardFactors_apply] at h
  rw [Finsupp.sum, Nat.support_factorization] at h
  rw [h, Nat.cast_sum]

lemma factorization_pos_of_mem {m q : ℕ} (hm : m ≠ 0) (hq : q ∈ Nat.primeFactors m) :
    0 < m.factorization q := by
  obtain ⟨hp, hdvd, -⟩ := Nat.mem_primeFactors.mp hq
  exact hp.factorization_pos_of_dvd hm hdvd

lemma log_m_le_two_log_y {n m : ℕ} (hn : 3 ≤ n) (hm : m ∈ window n) :
    Real.log (m : ℝ) ≤ 2 * Real.log (y n) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by
    have := one_lt_of_mem_window (by omega) hm
    exact_mod_cast (by omega : 0 < m)
  have hyle : (0 : ℝ) < y n := y_pos (by omega)
  have hle : (m : ℝ) ≤ y n ^ 2 := window_le_sq hm
  calc Real.log (m : ℝ) ≤ Real.log (y n ^ 2) := Real.log_le_log hmpos hle
    _ = 2 * Real.log (y n) := by rw [Real.log_pow]; push_cast; ring

/-- At most one prime factor of a window element can be `≥ y`, and it appears
with multiplicity one. -/
lemma big_factorization_le_one {n m : ℕ} (hn : 3 ≤ n) (hm : m ∈ window n) :
    (∑ q ∈ (Nat.primeFactors m).filter (fun q : ℕ => y n ≤ (q : ℝ)),
      (Nat.factorization m q : ℝ)) ≤ 1 := by
  have hmpos : 0 < m := by
    have := one_lt_of_mem_window (by omega) hm
    omega
  have hm0 : m ≠ 0 := hmpos.ne'
  have hbig : ∀ q ∈ (Nat.primeFactors m).filter (fun q : ℕ => y n ≤ (q : ℝ)), n + 1 ≤ q := by
    intro q hq
    rw [Finset.mem_filter] at hq
    have hlt : (n : ℝ) < (q : ℝ) := lt_of_lt_of_le (n_lt_y (by omega)) hq.2
    have : n < q := by exact_mod_cast hlt
    omega
  have hfac1 : ∀ q ∈ (Nat.primeFactors m).filter (fun q : ℕ => y n ≤ (q : ℝ)),
      Nat.factorization m q = 1 := by
    intro q hq
    have hqP : q ∈ Nat.primeFactors m := (Finset.mem_filter.mp hq).1
    have hpos := factorization_pos_of_mem hm0 hqP
    have hle : Nat.factorization m q ≤ 1 := by
      by_contra hcon
      have h2 : 2 ≤ Nat.factorization m q := by omega
      have hdvd : q ^ 2 ∣ m := by
        rw [← Nat.factorization_le_iff_dvd
          (pow_ne_zero 2 (Nat.prime_of_mem_primeFactors hqP).ne_zero) hm0]
        intro p
        rw [Nat.Prime.factorization_pow (Nat.prime_of_mem_primeFactors hqP)]
        by_cases hp : p = q
        · subst hp
          simp only [Finsupp.single_eq_same]
          exact_mod_cast h2
        · rw [Finsupp.single_eq_of_ne hp]
          exact Nat.zero_le _
      have hle2 : q ^ 2 ≤ m := Nat.le_of_dvd hmpos hdvd
      have hqge : n + 1 ≤ q := hbig q hq
      have hsq : (n + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hqge 2
      have hle' : (n + 1) ^ 2 ≤ m := le_trans hsq hle2
      have hbound := (window_mem hm).2
      have hsq' : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
      omega
    omega
  have hcard : ((Nat.primeFactors m).filter (fun q : ℕ => y n ≤ (q : ℝ))).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro q1 hq1 q2 hq2
    by_contra hne
    have hq1P : q1 ∈ Nat.primeFactors m := (Finset.mem_filter.mp hq1).1
    have hq2P : q2 ∈ Nat.primeFactors m := (Finset.mem_filter.mp hq2).1
    have hp1 : Nat.Prime q1 := Nat.prime_of_mem_primeFactors hq1P
    have hp2 : Nat.Prime q2 := Nat.prime_of_mem_primeFactors hq2P
    have hpos1 := factorization_pos_of_mem hm0 hq1P
    have hpos2 := factorization_pos_of_mem hm0 hq2P
    have hdvd : q1 * q2 ∣ m := by
      rw [← Nat.factorization_le_iff_dvd (mul_ne_zero hp1.ne_zero hp2.ne_zero) hm0]
      intro p
      have hfac : (q1 * q2).factorization = q1.factorization + q2.factorization :=
        Nat.factorization_mul (a := q1) (b := q2) hp1.ne_zero hp2.ne_zero
      rw [hfac, hp1.factorization, hp2.factorization, Finsupp.add_apply]
      by_cases h1 : p = q1
      · rw [h1, Finsupp.single_eq_same]
        by_cases h2 : q1 = q2
        · exact absurd h2 hne
        · rw [Finsupp.single_eq_of_ne h2, add_zero]
          omega
      · rw [Finsupp.single_eq_of_ne h1, zero_add]
        by_cases h2 : p = q2
        · rw [h2, Finsupp.single_eq_same]
          omega
        · rw [Finsupp.single_eq_of_ne h2]
          omega
    have hle : q1 * q2 ≤ m := Nat.le_of_dvd hmpos hdvd
    have h1 := hbig q1 hq1
    have h2 := hbig q2 hq2
    have hge : (n + 1) * (n + 1) ≤ q1 * q2 := Nat.mul_le_mul h1 h2
    have hbound := (window_mem hm).2
    nlinarith [hle, hge, hbound]
  calc (∑ q ∈ (Nat.primeFactors m).filter (fun q : ℕ => y n ≤ (q : ℝ)),
        (Nat.factorization m q : ℝ))
      = ∑ q ∈ (Nat.primeFactors m).filter (fun q : ℕ => y n ≤ (q : ℝ)), (1 : ℝ) := by
        exact Finset.sum_congr rfl fun q hq => by rw [hfac1 q hq]; norm_num
    _ = (((Nat.primeFactors m).filter (fun q : ℕ => y n ≤ (q : ℝ))).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ 1 := by exact_mod_cast hcard

/-- For a window element with `Ω ≥ 3` the Richert weight is non-positive. -/
lemma weight_nonpos_of_three_le {n m : ℕ} (hn : 3 ≤ n) (hm : m ∈ rough n)
    (h3 : 3 ≤ m.primeFactorsList.length) : weight n m ≤ 0 := by
  have hwin : m ∈ window n := (Finset.mem_filter.mp hm).1
  have hrough : n ≤ m.minFac ^ 4 := (Finset.mem_filter.mp hm).2
  have hmpos : 0 < m := by
    have := one_lt_of_mem_window (by omega) hwin
    omega
  have hm0 : m ≠ 0 := hmpos.ne'
  have hyle : (0 : ℝ) < y n := y_pos (by omega)
  have hlogy : (0 : ℝ) < Real.log (y n) := Real.log_pos (one_lt_y (by omega))
  set A : Finset ℕ := (Nat.primeFactors m).filter (fun q : ℕ => (q : ℝ) < y n) with hA
  set Bl : Finset ℕ := (Nat.primeFactors m).filter (fun q : ℕ => y n ≤ (q : ℝ)) with hBl
  -- the two sums
  set σA : ℝ := ∑ q ∈ A, (Nat.factorization m q : ℝ) with hσA_def
  set σB : ℝ := ∑ q ∈ Bl, (Nat.factorization m q : ℝ) with hσB_def
  set τA : ℝ := ∑ q ∈ A, (Nat.factorization m q : ℝ) * Real.log (q : ℝ) with hτA_def
  set τB : ℝ := ∑ q ∈ Bl, (Nat.factorization m q : ℝ) * Real.log (q : ℝ) with hτB_def
  have hpart : Disjoint A Bl ∧ A ∪ Bl = Nat.primeFactors m := by
    constructor
    · rw [Finset.disjoint_left]
      intro a ha hb
      rw [hA, Finset.mem_filter] at ha
      rw [hBl, Finset.mem_filter] at hb
      linarith [ha.2, hb.2]
    · ext q; simp only [hA, hBl, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        rcases lt_or_ge ((q : ℝ)) (y n) with hlt | hge
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h, hge⟩
  have hσ : σA + σB = (m.primeFactorsList.length : ℝ) := by
    rw [length_eq_sum_factorization]
    rw [hσA_def, hσB_def, ← hpart.2]
    rw [Finset.sum_union hpart.1]
  have hτ : τA + τB = Real.log (m : ℝ) := by
    rw [log_eq_sum_factorization hm0]
    rw [hτA_def, hτB_def, ← hpart.2]
    rw [Finset.sum_union hpart.1]
  have hσB : σB ≤ 1 := by
    rw [hσB_def, hBl]
    exact big_factorization_le_one hn hwin
  have hτB0 : 0 ≤ τB := by
    rw [hτB_def]
    apply Finset.sum_nonneg
    intro q hq
    have hqP : q ∈ Nat.primeFactors m := (Finset.mem_filter.mp hq).1
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by
      have := (Nat.prime_of_mem_primeFactors hqP).two_le
      exact_mod_cast this
    exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  -- bound on the weighted small-factor sum
  have hS : (∑ q ∈ A, (Nat.factorization m q : ℝ) * (1 - Real.log (q : ℝ) / Real.log (y n)))
      = σA - τA / Real.log (y n) := by
    rw [hσA_def, hτA_def]
    have h1 : ∀ q : ℕ, (Nat.factorization m q : ℝ) * (1 - Real.log (q : ℝ) / Real.log (y n))
        = (Nat.factorization m q : ℝ) - (Nat.factorization m q : ℝ) * Real.log (q : ℝ) / Real.log (y n) := by
      intro q; ring
    rw [Finset.sum_congr rfl (fun q _ => h1 q), Finset.sum_sub_distrib, Finset.sum_div]
  have hweight : weight n m = 1 - ∑ q ∈ A,
      (Nat.factorization m q : ℝ) * (1 - Real.log (q : ℝ) / Real.log (y n)) := by
    simp only [weight, hA]
  rw [hweight, hS]
  -- now compare
  have hΩ3 : (3 : ℝ) ≤ (m.primeFactorsList.length : ℝ) := by exact_mod_cast h3
  have hlogm : Real.log (m : ℝ) ≤ 2 * Real.log (y n) := log_m_le_two_log_y hn hwin
  rcases Finset.eq_empty_or_nonempty Bl with hB | hB
  · have hσB0 : σB = 0 := by rw [hσB_def, hB]; simp
    have hτBz : τB = 0 := by rw [hτB_def, hB]; simp
    have hσA : σA = (m.primeFactorsList.length : ℝ) := by linarith
    have hτA' : τA = Real.log (m : ℝ) := by linarith
    have hdiv : τA / Real.log (y n) ≤ 2 := by
      rw [hτA', div_le_iff₀ hlogy]
      linarith
    have : (3:ℝ) - 2 ≤ σA - τA / Real.log (y n) := by linarith
    linarith
  · -- one big prime factor
    obtain ⟨q0, hq0⟩ := hB
    have hq0P : q0 ∈ Nat.primeFactors m := (Finset.mem_filter.mp hq0).1
    have hq0y : y n ≤ (q0 : ℝ) := (Finset.mem_filter.mp hq0).2
    have hv0 : 0 < Nat.factorization m q0 := factorization_pos_of_mem hm0 hq0P
    have hσB1 : 1 ≤ σB := by
      rw [hσB_def]
      have hsingle : (Nat.factorization m q0 : ℝ) ≤ ∑ q ∈ Bl, (Nat.factorization m q : ℝ) := by
        apply Finset.single_le_sum (f := fun q => (Nat.factorization m q : ℝ))
        · intro q _; positivity
        · exact hq0
      have : (1 : ℝ) ≤ (Nat.factorization m q0 : ℝ) := by exact_mod_cast hv0
      linarith
    have hτB1 : Real.log (y n) ≤ τB := by
      rw [hτB_def]
      have hsingle : (Nat.factorization m q0 : ℝ) * Real.log (q0 : ℝ) ≤
          ∑ q ∈ Bl, (Nat.factorization m q : ℝ) * Real.log (q : ℝ) := by
        apply Finset.single_le_sum (f := fun q => (Nat.factorization m q : ℝ) * Real.log (q : ℝ))
        · intro q hq
          positivity
        · exact hq0
      have hq0log : Real.log (y n) ≤ Real.log (q0 : ℝ) := Real.log_le_log hyle hq0y
      have hv01 : (1 : ℝ) ≤ (Nat.factorization m q0 : ℝ) := by exact_mod_cast hv0
      have hq0pos : (0 : ℝ) < (q0 : ℝ) := by
        have := Nat.pos_of_mem_primeFactors hq0P
        exact_mod_cast this
      have hlogq0 : 0 ≤ Real.log (q0 : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq0P).one_le)
      nlinarith
    have hσB_eq : σB = 1 := le_antisymm hσB hσB1
    have hσA : σA = (m.primeFactorsList.length : ℝ) - 1 := by linarith
    have hτA' : τA = Real.log (m : ℝ) - τB := by linarith
    have hτAle : τA ≤ Real.log (y n) := by
      rw [hτA']
      linarith
    have hdiv : τA / Real.log (y n) ≤ 1 := by
      rw [div_le_one hlogy]
      exact hτAle
    have : (3:ℝ) - 2 ≤ σA - τA / Real.log (y n) := by linarith
    linarith






lemma minFac_eq_self_of_prime {p : ℕ} (hp : p.Prime) : p.minFac = p := by
  rcases hp.eq_one_or_self_of_dvd (p.minFac) (Nat.minFac_dvd p) with h | h
  · exact absurd h (Nat.minFac_prime hp.ne_one).ne_one
  · exact h

lemma primeFactors_prime_eq_singleton {p : ℕ} (hp : p.Prime) :
    Nat.primeFactors p = {p} := by
  simp [Nat.primeFactors, Nat.primeFactorsList_prime hp]

/-! ## The weight of a prime is one -/

lemma weight_eq_one_of_prime {n p : ℕ} (hn : 3 ≤ n) (hp : p.Prime) (hmem : p ∈ window n) :
    weight n p = 1 := by
  have hpy : y n < (p : ℝ) := by
    have h1 : y n < (n : ℝ) + 1 := y_lt_succ n
    have h2 : (n : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by
      have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have h3 : (n : ℝ) ^ 2 < (p : ℝ) := window_gt_sq hmem
    linarith
  unfold weight
  have hf : (Nat.primeFactors p).filter (fun q : ℕ => (q : ℝ) < y n) = ∅ := by
    rw [primeFactors_prime_eq_singleton hp, Finset.filter_singleton,
      if_neg (not_lt.mpr (le_of_lt hpy))]
  rw [hf]
  simp

/-- The primes of the window are exactly the `Ω = 1` rough elements. -/
lemma primeWindow_eq_rough_length_one {n : ℕ} (hn : 3 ≤ n) :
    primeWindow n = (rough n).filter (fun m => m.primeFactorsList.length = 1) := by
  ext m
  constructor
  · intro hm
    have hm' : m ∈ (window n).filter Nat.Prime := hm
    obtain ⟨hwin, hp⟩ := Finset.mem_filter.mp hm'
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hwin, ?_⟩, ?_⟩
    · have h1 : m.minFac = m := minFac_eq_self_of_prime hp
      rw [h1]
      have h2 : n ^ 2 < m := by exact_mod_cast window_gt_sq hwin
      have hm1 : 1 ≤ m := by nlinarith
      calc n ≤ n ^ 2 := by nlinarith
        _ ≤ m := by nlinarith
        _ = m ^ 1 := (pow_one m).symm
        _ ≤ m ^ 4 := Nat.pow_le_pow_right hm1 (by norm_num)
    · rw [Nat.primeFactorsList_prime hp]; rfl
  · intro hm
    have hm1 : m ∈ rough n := (Finset.mem_filter.mp hm).1
    have hlen : m.primeFactorsList.length = 1 := (Finset.mem_filter.mp hm).2
    have hwin : m ∈ window n := (Finset.mem_filter.mp hm1).1
    refine Finset.mem_filter.mpr ⟨hwin, ?_⟩
    exact (ArithmeticFunction.cardFactors_eq_one_iff_prime).mp (by
      rw [ArithmeticFunction.cardFactors_apply]; exact hlen)

/-! ## The weight of a semiprime -/

lemma weight_eq_pairWeight {n m p r : ℕ} (hm : m = p * r) (hp : p.Prime) (hr : r.Prime)
    (hne : p ≠ r) (hpy : (p : ℝ) < y n) (hry : y n < (r : ℝ)) :
    weight n m = pairWeight n p := by
  subst hm
  unfold weight pairWeight
  have hfact : (p * r).factorization = p.factorization + r.factorization :=
    Nat.factorization_mul (a := p) (b := r) hp.ne_zero hr.ne_zero
  have hval : ∀ q, (p * r).factorization q
      = (if q = p then 1 else 0) + (if q = r then 1 else 0) := by
    intro q
    rw [hfact, hp.factorization, hr.factorization, Finsupp.add_apply,
      Finsupp.single_apply, Finsupp.single_apply]
    by_cases h1 : q = p
    · rw [if_pos h1, if_pos h1.symm]
      by_cases h2 : q = r
      · rw [if_pos h2, if_pos h2.symm]
      · rw [if_neg h2, if_neg (Ne.symm h2)]
    · rw [if_neg h1, if_neg (Ne.symm h1)]
      by_cases h2 : q = r
      · rw [if_pos h2, if_pos h2.symm]
      · rw [if_neg h2, if_neg (Ne.symm h2)]
  have hsupp : ∀ q, q ∈ Nat.primeFactors (p * r) ↔ q = p ∨ q = r := by
    intro q
    have h1 : q ∈ Nat.primeFactors (p * r) ↔ (p * r).factorization q ≠ 0 := by
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff
    rw [h1, hval q]
    by_cases hqp : q = p <;> by_cases hqr : q = r <;> simp [hqp, hqr]
  have hsingle : (Nat.primeFactors (p * r)).filter (fun q : ℕ => (q : ℝ) < y n) = {p} := by
    ext q
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hq, hlt⟩
      rcases (hsupp q).mp hq with h | h
      · exact h
      · rw [h] at hlt
        exact absurd hlt (not_lt.mpr (le_of_lt hry))
    · rintro hq
      rw [hq]
      exact ⟨(hsupp p).mpr (Or.inl rfl), hpy⟩
  rw [hsingle, Finset.sum_singleton, hval p]
  simp [hne]






/-- The `Ω = 2` rough elements of the window. -/
def Ms (n : ℕ) : Finset ℕ := (rough n).filter (fun m => m.primeFactorsList.length = 2)

/-- The admissible smaller factors. -/
def Q (n : ℕ) : Finset ℕ := (Finset.Icc 2 n).filter (fun q => q.Prime ∧ n ≤ q ^ 4)

lemma smallQ_union_largeQ (n : ℕ) : smallQ n ∪ largeQ n = Q n := by
  ext q
  simp only [smallQ, largeQ, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro (⟨h, hp, h4, h2⟩ | ⟨h, hp, h4, h2⟩) <;> exact ⟨h, hp, h4⟩
  · rintro ⟨h, hp, h4⟩
    rcases le_or_gt (q ^ 2) n with h2 | h2
    · exact Or.inl ⟨h, hp, h4, h2⟩
    · exact Or.inr ⟨h, hp, h4, h2⟩

lemma smallQ_disjoint_largeQ (n : ℕ) : Disjoint (smallQ n) (largeQ n) := by
  rw [Finset.disjoint_left]
  intro q h1 h2
  simp only [smallQ, largeQ, Finset.mem_filter] at h1 h2
  omega

lemma Csmall_add_Clarge_eq (n : ℕ) :
    Csmall n + Clarge n = ∑ q ∈ Q n, pairWeight n q * ((cofactorPrimes n q).card : ℝ) := by
  rw [Csmall, Clarge, ← smallQ_union_largeQ, Finset.sum_union (smallQ_disjoint_largeQ n)]

/-- Exact structure of an `Ω = 2` rough element. -/
lemma semiprime_structure {n m : ℕ} (hn : 3 ≤ n) (hm : m ∈ rough n)
    (h2 : m.primeFactorsList.length = 2) :
    (m.minFac).Prime ∧ (m / m.minFac).Prime ∧ m.minFac ≤ m / m.minFac ∧
    m = m.minFac * (m / m.minFac) ∧ (m.minFac : ℝ) < y n ∧
    y n < ((m / m.minFac : ℕ) : ℝ) ∧
    m.minFac ∈ Finset.Icc 2 n ∧ n ≤ m.minFac ^ 4 ∧
    (m / m.minFac) ∈ cofactorPrimes n m.minFac := by
  have hwin : m ∈ window n := (Finset.mem_filter.mp hm).1
  have hrough : n ≤ m.minFac ^ 4 := (Finset.mem_filter.mp hm).2
  have hm1 : 1 < m := one_lt_of_mem_window (by omega) hwin
  have hm0 : m ≠ 0 := by omega
  have hp : (m.minFac).Prime := Nat.minFac_prime hm1.ne'
  have hpdvd : m.minFac ∣ m := Nat.minFac_dvd m
  have hmul : m.minFac * (m / m.minFac) = m := Nat.mul_div_cancel' hpdvd
  have hdiv0 : m / m.minFac ≠ 0 := by
    intro h
    rw [h, mul_zero] at hmul
    omega
  have hcm : ArithmeticFunction.cardFactors m
      = ArithmeticFunction.cardFactors m.minFac +
        ArithmeticFunction.cardFactors (m / m.minFac) := by
    conv_lhs => rw [← hmul]
    exact ArithmeticFunction.cardFactors_mul hp.ne_zero hdiv0
  rw [ArithmeticFunction.cardFactors_apply] at hcm
  have hΩp : ArithmeticFunction.cardFactors m.minFac = 1 :=
    ArithmeticFunction.cardFactors_apply_prime hp
  have hΩr : ArithmeticFunction.cardFactors (m / m.minFac) = 1 := by omega
  have hr : (m / m.minFac).Prime :=
    (ArithmeticFunction.cardFactors_eq_one_iff_prime).mp hΩr
  have hpr : m.minFac ≤ m / m.minFac := by
    apply Nat.minFac_le_of_dvd hr.two_le
    exact ⟨m.minFac, by rw [mul_comm]; exact hmul.symm⟩
  have hp2 : m.minFac ^ 2 ≤ m := by
    calc m.minFac ^ 2 = m.minFac * m.minFac := by ring
      _ ≤ m.minFac * (m / m.minFac) := Nat.mul_le_mul_left _ hpr
      _ = m := hmul
  have hp_le_y : (m.minFac : ℝ) ≤ y n := y_le_of_pow_le (hp2.trans (window_mem hwin).2)
  have hp_ne_y : (m.minFac : ℝ) ≠ y n := by
    intro hEq
    have h1 : (n : ℝ) < (m.minFac : ℝ) := hEq ▸ n_lt_y (by omega)
    have h2 : (m.minFac : ℝ) < (n : ℝ) + 1 := hEq ▸ y_lt_succ n
    have h3 : n < m.minFac := by exact_mod_cast h1
    have h4 : m.minFac < n + 1 := by exact_mod_cast h2
    omega
  have hpy : (m.minFac : ℝ) < y n := lt_of_le_of_ne hp_le_y hp_ne_y
  have hry : y n < ((m / m.minFac : ℕ) : ℝ) := by
    by_contra hcon
    have hle : ((m / m.minFac : ℕ) : ℝ) ≤ y n := not_lt.mp hcon
    have hr_le_succ : m / m.minFac < n + 1 := by
      have : ((m / m.minFac : ℕ) : ℝ) < (n : ℝ) + 1 := lt_of_le_of_lt hle (y_lt_succ n)
      exact_mod_cast this
    have hr_le_n : m / m.minFac ≤ n := by omega
    have hm_le : m ≤ n ^ 2 := by
      calc m = m.minFac * (m / m.minFac) := hmul.symm
        _ ≤ (m / m.minFac) * (m / m.minFac) := Nat.mul_le_mul_right _ hpr
        _ ≤ n * n := Nat.mul_le_mul hr_le_n hr_le_n
        _ = n ^ 2 := by ring
    have := (window_mem hwin).1
    omega
  have hp_le_n : m.minFac ≤ n := by
    by_contra hcon
    have h1 : n + 1 ≤ m.minFac := by omega
    have h2 : (n + 1) ^ 2 ≤ m.minFac ^ 2 := Nat.pow_le_pow_left h1 2
    have h3 : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
    have h4 := (window_mem hwin).2
    omega
  have hcof : (m / m.minFac) ∈ cofactorPrimes n m.minFac := by
    rw [cofactorPrimes, Finset.mem_filter, Finset.mem_Ioc]
    have hpos : 0 < m.minFac := hp.pos
    refine ⟨⟨?_, ?_⟩, hr⟩
    · rw [Nat.div_lt_iff_lt_mul hpos]
      calc n ^ 2 < m := (window_mem hwin).1
        _ = m.minFac * (m / m.minFac) := hmul.symm
        _ = (m / m.minFac) * m.minFac := by ring
    · rw [Nat.le_div_iff_mul_le hpos]
      calc (m / m.minFac) * m.minFac = m := by rw [mul_comm]; exact hmul
        _ ≤ n ^ 2 + 2 * n := (window_mem hwin).2
  exact ⟨hp, hr, hpr, hmul.symm, hpy, hry, Finset.mem_Icc.mpr ⟨hp.two_le, hp_le_n⟩,
    hrough, hcof⟩






lemma minFac_mul_eq_left {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hqr : q < r) :
    (q * r).minFac = q := by
  have hpos : 0 < q * r := Nat.mul_pos hq.pos hr.pos
  have hne1 : q * r ≠ 1 := by
    have h4 : 2 * 2 ≤ q * r := Nat.mul_le_mul hq.two_le hr.two_le
    omega
  have hle : (q * r).minFac ≤ q :=
    Nat.minFac_le_of_dvd hq.two_le (Dvd.intro r rfl)
  have hp : (q * r).minFac.Prime := Nat.minFac_prime hne1
  have hdvd : (q * r).minFac ∣ q * r := Nat.minFac_dvd _
  rcases hp.dvd_mul.mp hdvd with h | h
  · rcases hq.eq_one_or_self_of_dvd _ h with h1 | h1
    · exact absurd h1 hp.ne_one
    · exact h1
  · rcases hr.eq_one_or_self_of_dvd _ h with h1 | h1
    · exact absurd h1 hp.ne_one
    · omega

lemma div_mul_eq_right {q r : ℕ} (hq : 0 < q) : (q * r) / q = r :=
  Nat.mul_div_right r hq

/-- A pair counted by `Csmall`/`Clarge` yields an `Ω = 2` rough element. -/
lemma mem_Ms_of_pair {n q r : ℕ} (hn : 3 ≤ n) (hq : q ∈ Q n)
    (hr : r ∈ cofactorPrimes n q) : q * r ∈ Ms n := by
  rw [Q, Finset.mem_filter, Finset.mem_Icc] at hq
  obtain ⟨⟨hq2, hqn⟩, hqP, hq4⟩ := hq
  rw [cofactorPrimes, Finset.mem_filter, Finset.mem_Ioc] at hr
  obtain ⟨⟨hrlo, hrhi⟩, hrP⟩ := hr
  have hqpos : 0 < q := hqP.pos
  have h3 : n ^ 2 < q * r := by
    by_contra hcon
    have hle : q * r ≤ n ^ 2 := by omega
    have h1 : r ≤ n ^ 2 / q := by
      rw [Nat.le_div_iff_mul_le hqpos]
      calc r * q = q * r := by ring
        _ ≤ n ^ 2 := hle
    omega
  have h4 : q * r ≤ n ^ 2 + 2 * n := by
    have h1 : r * q ≤ n ^ 2 + 2 * n := by
      rw [Nat.le_div_iff_mul_le hqpos] at hrhi
      exact hrhi
    calc q * r = r * q := by ring
      _ ≤ n ^ 2 + 2 * n := h1
  have hqr : q < r := by
    have hn_lt_r : n < r := by
      by_contra hcon
      have hrn : r ≤ n := by omega
      have : q * r ≤ n * n := Nat.mul_le_mul hqn hrn
      nlinarith
    omega
  have hmin : (q * r).minFac = q := minFac_mul_eq_left hqP hrP hqr
  have hΩ : ArithmeticFunction.cardFactors (q * r) = 2 := by
    rw [ArithmeticFunction.cardFactors_mul hqP.ne_zero hrP.ne_zero,
      ArithmeticFunction.cardFactors_apply_prime hqP,
      ArithmeticFunction.cardFactors_apply_prime hrP]
  have hwin : q * r ∈ window n := by
    rw [window, Finset.mem_Ioc]
    exact ⟨h3, h4⟩
  have hrough : n ≤ (q * r).minFac ^ 4 := by rw [hmin]; exact hq4
  have hlen : (q * r).primeFactorsList.length = 2 := by
    rw [← ArithmeticFunction.cardFactors_apply]; exact hΩ
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hwin, hrough⟩, hlen⟩






lemma sum_pairWeight_eq_sigma (n : ℕ) :
    (∑ q ∈ Q n, pairWeight n q * ((cofactorPrimes n q).card : ℝ))
      = ∑ x ∈ (Q n).sigma (fun q => cofactorPrimes n q), pairWeight n x.1 := by
  rw [← Finset.sum_sigma' (s := Q n) (t := fun q => cofactorPrimes n q)
    (f := fun a _ => pairWeight n a)]
  apply Finset.sum_congr rfl
  intro q _
  have hcard : ((cofactorPrimes n q).card : ℝ) = ∑ _r ∈ cofactorPrimes n q, (1 : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hcard, Finset.mul_sum]
  simp

/-- The `Ω = 2` part of the Richert sum is exactly the two semiprime caps. -/
theorem semiprime_sum_eq (n : ℕ) (hn : 3 ≤ n) :
    (∑ m ∈ Ms n, weight n m) = Csmall n + Clarge n := by
  rw [Csmall_add_Clarge_eq, sum_pairWeight_eq_sigma]
  refine Finset.sum_bij (fun m _ => (⟨m.minFac, m / m.minFac⟩ : Sigma fun _ => ℕ)) ?_ ?_ ?_ ?_
  · -- membership
    intro m hm
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := semiprime_structure hn
      (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hm).2
    rw [Finset.mem_sigma]
    exact ⟨Finset.mem_filter.mpr ⟨h7, h1, h8⟩, h9⟩
  · -- injectivity
    intro m1 hm1 m2 hm2 heq
    have h1 : m1.minFac = m2.minFac := by simpa using congrArg Sigma.fst heq
    have h2 : m1 / m1.minFac = m2 / m2.minFac := by simpa using congrArg Sigma.snd heq
    have hm1' : m1 = m1.minFac * (m1 / m1.minFac) :=
      (semiprime_structure hn (Finset.mem_filter.mp hm1).1 (Finset.mem_filter.mp hm1).2).2.2.2.1
    have hm2' : m2 = m2.minFac * (m2 / m2.minFac) :=
      (semiprime_structure hn (Finset.mem_filter.mp hm2).1 (Finset.mem_filter.mp hm2).2).2.2.2.1
    calc m1 = m1.minFac * (m1 / m1.minFac) := hm1'
      _ = m1.minFac * (m2 / m2.minFac) := by rw [h2]
      _ = m2.minFac * (m2 / m2.minFac) := by rw [h1]
      _ = m2 := hm2'.symm
  · -- surjectivity
    rintro ⟨q, r⟩ hmem
    obtain ⟨hqQ, hrcof⟩ := Finset.mem_sigma.mp hmem
    have hqQ' : q ∈ Q n := hqQ
    have hrcof' : r ∈ cofactorPrimes n q := hrcof
    refine ⟨q * r, mem_Ms_of_pair hn hqQ' hrcof', ?_⟩
    have hqP : q.Prime := (Finset.mem_filter.mp hqQ').2.1
    have hrP : r.Prime := (Finset.mem_filter.mp hrcof').2
    have hqn : q ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hqQ').1).2
    have hqpos : 0 < q := hqP.pos
    have hrn : n < r := by
      have hlo : n ^ 2 / q < r := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hrcof').1).1
      by_contra hcon
      have hrn' : r ≤ n := by omega
      have hle : q * r ≤ n * n := Nat.mul_le_mul hqn hrn'
      have h1 : r ≤ n ^ 2 / q := by
        rw [Nat.le_div_iff_mul_le hqpos]
        calc r * q = q * r := by ring
          _ ≤ n * n := hle
          _ = n ^ 2 := by ring
      omega
    have hqr : q < r := by omega
    have hmin : (q * r).minFac = q := minFac_mul_eq_left hqP hrP hqr
    have hdiv : q * r / q = r := Nat.mul_div_right r hqpos
    rw [hmin, hdiv]
  · -- weight agreement
    intro m hm
    obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := semiprime_structure hn
      (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hm).2
    refine weight_eq_pairWeight h4 h1 h2 ?_ h5 h6
    intro h
    have hcast : ((m.minFac : ℕ) : ℝ) = ((m / m.minFac : ℕ) : ℝ) := by exact_mod_cast h
    linarith






lemma sum_filter_rest_eq (n : ℕ) (hn : 3 ≤ n) :
    (∑ m ∈ (rough n).filter (fun m => m.primeFactorsList.length = 1), weight n m)
      + (∑ m ∈ (rough n).filter (fun m => m.primeFactorsList.length = 2), weight n m)
      + (∑ m ∈ (rough n).filter (fun m => m.primeFactorsList.length ≠ 1 ∧
          m.primeFactorsList.length ≠ 2), weight n m)
      = W n := by
  rw [W]
  rw [Finset.sum_filter (s := rough n) (p := fun m => m.primeFactorsList.length = 1)
    (f := weight n)]
  rw [Finset.sum_filter (s := rough n) (p := fun m => m.primeFactorsList.length = 2)
    (f := weight n)]
  rw [Finset.sum_filter (s := rough n)
    (p := fun m => m.primeFactorsList.length ≠ 1 ∧ m.primeFactorsList.length ≠ 2)
    (f := weight n)]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  have hm1 : 1 < m := one_lt_of_mem_window (by omega) (Finset.mem_filter.mp hm).1
  have hpos : 0 < m.primeFactorsList.length := by
    rw [← ArithmeticFunction.cardFactors_apply]
    exact ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hm1
  by_cases h1 : m.primeFactorsList.length = 1 <;>
    by_cases h2 : m.primeFactorsList.length = 2 <;> simp [h1, h2] <;> omega

/-- **The assembly inequality.**  The Richert sum is at most the number of primes
in the window plus the two semiprime caps. -/
theorem W_le_primeWindow_add_C (n : ℕ) (hn : 3 ≤ n) :
    W n ≤ ((primeWindow n).card : ℝ) + Csmall n + Clarge n := by
  have hprime : (∑ m ∈ (rough n).filter (fun m => m.primeFactorsList.length = 1), weight n m)
      = ((primeWindow n).card : ℝ) := by
    rw [primeWindow_eq_rough_length_one hn]
    have h : (∑ m ∈ (rough n).filter (fun m => m.primeFactorsList.length = 1), weight n m)
        = ∑ m ∈ (rough n).filter (fun m => m.primeFactorsList.length = 1), (1 : ℝ) :=
      Finset.sum_congr rfl fun m hm => by
        obtain ⟨hmrough, hlen⟩ := Finset.mem_filter.mp hm
        obtain ⟨hwin, -⟩ := Finset.mem_filter.mp hmrough
        have hp : m.Prime := (ArithmeticFunction.cardFactors_eq_one_iff_prime).mp (by
          rw [ArithmeticFunction.cardFactors_apply]; exact hlen)
        exact weight_eq_one_of_prime hn hp hwin
    rw [h, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsem : (∑ m ∈ (rough n).filter (fun m => m.primeFactorsList.length = 2), weight n m)
      = Csmall n + Clarge n := semiprime_sum_eq n hn
  have hrest : (∑ m ∈ (rough n).filter (fun m => m.primeFactorsList.length ≠ 1 ∧
      m.primeFactorsList.length ≠ 2), weight n m) ≤ 0 := by
    apply Finset.sum_nonpos
    intro m hm
    have hmem := Finset.mem_filter.mp hm
    obtain ⟨hrough, hlen1, hlen2⟩ := hmem
    have hlen : 3 ≤ m.primeFactorsList.length := by
      have hpos : 1 ≤ m.primeFactorsList.length := by
        have hm1 : 1 < m := one_lt_of_mem_window (by omega) (Finset.mem_filter.mp hrough).1
        rw [← ArithmeticFunction.cardFactors_apply]
        exact Nat.succ_le_of_lt (by
          simpa only [ArithmeticFunction.cardFactors_apply] using
            (ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hm1))
      omega
    exact weight_nonpos_of_three_le hn hrough hlen
  have hsplit := sum_filter_rest_eq n hn
  linarith

/-- **The blue-sieve program forces a quantitative Legendre statement.** -/
theorem prime_density_of_program (hfloor : WeightFloor) (hs : SmallCap) (hl : LargeCap) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N,
      (1 / 12 : ℝ) * n / Real.log n ≤ ((primeWindow n).card : ℝ) := by
  obtain ⟨N1, hN1, h1⟩ := hfloor
  obtain ⟨N2, hN2, h2⟩ := hs
  obtain ⟨N3, hN3, h3⟩ := hl
  refine ⟨max (max N1 N2) (max N3 3), by omega, fun n hn => ?_⟩
  have hn3 : 3 ≤ n := by
    have := le_max_right N3 3
    omega
  have hb := W_le_primeWindow_add_C n hn3
  have h1' := h1 n (by omega)
  have h2' := h2 n (by omega)
  have h3' := h3 n (by omega)
  have hc : Csmall n + Clarge n ≤ (5 / 4 : ℝ) * n / Real.log n := by
    have h35 : (3 / 8 : ℝ) * n / Real.log n + (7 / 8 : ℝ) * n / Real.log n
        = (5 / 4 : ℝ) * n / Real.log n := by ring
    linarith
  have hkey : (4 / 3 : ℝ) * n / Real.log n ≤ ((primeWindow n).card : ℝ) + Csmall n + Clarge n :=
    le_trans h1' hb
  have hsub : (4 / 3 : ℝ) * n / Real.log n - (5 / 4 : ℝ) * n / Real.log n
      = (1 / 12 : ℝ) * n / Real.log n := by ring
  linarith

/-- In particular every sufficiently large square window contains a prime. -/
theorem legendre_of_program (hfloor : WeightFloor) (hs : SmallCap) (hl : LargeCap) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N, ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p ≤ n ^ 2 + 2 * n := by
  obtain ⟨N, hN, h⟩ := prime_density_of_program hfloor hs hl
  refine ⟨N, hN, fun n hn => ?_⟩
  have hpos : 0 < ((primeWindow n).card : ℝ) := by
    have hn3 : 3 ≤ n := le_trans hN hn
    have h1 : (0 : ℝ) < (1 / 12 : ℝ) * n / Real.log n := by
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      positivity
    linarith [h n hn]
  have hne : (primeWindow n).Nonempty := by
    rw [← Finset.card_pos]
    exact_mod_cast hpos
  obtain ⟨p, hp⟩ := hne
  rw [primeWindow, Finset.mem_filter, window, Finset.mem_Ioc] at hp
  exact ⟨p, hp.2, hp.1.1, hp.1.2⟩



end
end SievePort
