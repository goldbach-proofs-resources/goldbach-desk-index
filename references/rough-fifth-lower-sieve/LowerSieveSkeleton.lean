/-
# Ω = 3 lower-sieve skeleton for `L-goldbach-red-team-a-rough-fifth-composite-mass`

This file does **not** prove the frozen statement.  It makes the statement
machine-checkable and reduces it to five explicit quantitative inputs (the
"lower-sieve budgets"), each of which is a named gap in the current toolbox.

The frozen target counts primes `p` in the central third `(N/3, 2N/3)` such
that `m = N - p` is `N^(1/5)`-rough and squarefree with exactly three prime
factors.  Because every `m` in the candidate set is `N^(1/5)`-rough, it has
`Ω(m) ≤ 4` (`Conjectures.Goldbach.RoughFifthBridge`).  Hence the candidate set
splits by `Ω(m)` into the four squarefree classes `k = 1,2,3,4` plus the
non-squarefree part, and

  `|K₃| ≥ |C| - |K₁| - |K₂| - |K₄| - |K_nsf|`.

So a proof of the frozen statement follows from a lower bound for `|C|` and
upper bounds for `K₁, K₂, K₄, K_nsf` **in the same normalisation**
`localFactor N · N / (log N)^2`.  The point of the file is that this
normalisation is exactly where the current upper-bound sieve loses its factor
(see the report for the numerical margins).

All declarations are proved; there is no `sorry` and no axiom beyond the
standard three.
-/
import Mathlib
import Conjectures.Goldbach.RoughFifthBridge

open Finset
open scoped BigOperators

namespace RoughFifthLowerSieve

/-! ## 1. Frozen objects, verbatim -/

/-- The central fifth-rough candidate set of the frozen task. -/
def Cand (N : ℕ) : Finset ℕ :=
  (range N).filter fun p =>
    Nat.Prime p ∧ N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p ∧ N < (N-p).minFac^5

/-- The odd-prime correction product `D(N)` of the frozen task. -/
noncomputable def localFactor (N : ℕ) : ℝ :=
  ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)

/-- The squarefree `k`-almost-prime part of the candidate set. -/
def Ksf (N k : ℕ) : Finset ℕ :=
  (Cand N).filter fun p =>
    Squarefree (N-p) ∧ ArithmeticFunction.cardFactors (N-p) = k

/-- The non-squarefree part of the candidate set. -/
def Knsf (N : ℕ) : Finset ℕ :=
  (Cand N).filter fun p => ¬ Squarefree (N-p)

/-- The right-hand side of the frozen statement. -/
def target (N : ℕ) : Finset ℕ :=
  (Cand N).filter fun p =>
    Squarefree (N-p) ∧ ArithmeticFunction.cardFactors (N-p) = 3

/-- The common normalisation of the five budgets. -/
noncomputable def scale (N : ℕ) : ℝ :=
  localFactor N * (N:ℝ) / (Real.log N)^2

/-! ## 2. Membership and the `Ω ≤ 4` bridge -/

lemma mem_Cand {N p : ℕ} :
    p ∈ Cand N ↔
      p < N ∧ Nat.Prime p ∧ N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p ∧
        N < (N-p).minFac^5 := by
  simp only [Cand, mem_filter, mem_range]

lemma one_lt_sub {N p : ℕ} (hp : p ∈ Cand N) : 1 < N - p :=
  (mem_Cand.mp hp).2.2.2.2.1

lemma sub_lt_self {N p : ℕ} (hp : p ∈ Cand N) : N - p < N := by
  have hpN := (mem_Cand.mp hp).1
  have hppos := (mem_Cand.mp hp).2.1.pos
  have hNpos : 0 < N := lt_trans hppos hpN
  exact Nat.sub_lt hNpos hppos

lemma rough_fifth {N p : ℕ} (hp : p ∈ Cand N) : N < (N-p).minFac^5 :=
  (mem_Cand.mp hp).2.2.2.2.2

/-- Every candidate complement is a product of at most four primes. -/
lemma cardFactors_le_four {N p : ℕ} (hp : p ∈ Cand N) :
    ArithmeticFunction.cardFactors (N-p) ≤ 4 :=
  Conjectures.Goldbach.RoughFifthBridge_aux.cardFactors_le_four
    (N-p) N (one_lt_sub hp) (sub_lt_self hp) (rough_fifth hp)

/-- Every candidate complement has at least one prime factor. -/
lemma one_le_cardFactors {N p : ℕ} (hp : p ∈ Cand N) :
    1 ≤ ArithmeticFunction.cardFactors (N-p) :=
  ArithmeticFunction.cardFactors_pos_iff_one_lt.2 (one_lt_sub hp)

/-- `Ksf N 1` is exactly the set of candidates whose complement is prime. -/
lemma Ksf_one_eq (N : ℕ) :
    Ksf N 1 = (Cand N).filter (fun p => Nat.Prime (N-p)) := by
  ext p
  simp only [Ksf, mem_filter]
  constructor
  · rintro ⟨hp, -, h1⟩
    exact ⟨hp, ArithmeticFunction.cardFactors_eq_one_iff_prime.mp h1⟩
  · rintro ⟨hp, hprime⟩
    refine ⟨hp, ?_, ArithmeticFunction.cardFactors_eq_one_iff_prime.mpr hprime⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqd
    have hdvd : q ∣ N-p := dvd_trans (dvd_mul_right q q) hqd
    have hqe : q = N-p := (Nat.prime_dvd_prime_iff_eq hq hprime).mp hdvd
    have hle : q*q ≤ N-p := Nat.le_of_dvd hprime.pos hqd
    rw [hqe] at hle
    have h2 : 2 ≤ q := hq.two_le
    nlinarith

lemma Ksf_subset (N k : ℕ) : Ksf N k ⊆ Cand N := by
  intro p hp
  exact (mem_filter.mp hp).1

lemma Knsf_subset (N : ℕ) : Knsf N ⊆ Cand N := by
  intro p hp
  exact (mem_filter.mp hp).1

/-- **Complement decomposition.**  Every candidate is either the `Ω = 3`
squarefree target, or one of `K₁, K₂, K₄`, or non-squarefree. -/
theorem Cand_subset_union (N : ℕ) :
    Cand N ⊆ Ksf N 3 ∪ (Ksf N 1 ∪ (Ksf N 2 ∪ (Ksf N 4 ∪ Knsf N))) := by
  intro p hp
  by_cases hsq : Squarefree (N-p)
  · have hk := cardFactors_le_four hp
    have hk1 := one_le_cardFactors hp
    by_cases h3 : ArithmeticFunction.cardFactors (N-p) = 3
    · exact mem_union_left _ (mem_filter.mpr ⟨hp, hsq, h3⟩)
    · have hcases : ArithmeticFunction.cardFactors (N-p) = 1 ∨
          ArithmeticFunction.cardFactors (N-p) = 2 ∨
          ArithmeticFunction.cardFactors (N-p) = 4 := by omega
      rcases hcases with h1 | h2 | h4
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hp, hsq, h1⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_union_left _
          (mem_filter.mpr ⟨hp, hsq, h2⟩)))
      · exact mem_union_right _ (mem_union_right _ (mem_union_right _
          (mem_union_left _ (mem_filter.mpr ⟨hp, hsq, h4⟩))))
  · exact mem_union_right _ (mem_union_right _ (mem_union_right _
      (mem_union_right _ (mem_filter.mpr ⟨hp, hsq⟩))))

/-- **Key inequality.**  The target mass is at least the total candidate mass
minus the four complementary classes. -/
theorem K3_lower_bound (N : ℕ) :
    ((Cand N).card : ℝ) ≤
      ((Ksf N 3).card : ℝ) + ((Ksf N 1).card : ℝ) + ((Ksf N 2).card : ℝ) +
        ((Ksf N 4).card : ℝ) + ((Knsf N).card : ℝ) := by
  have hsub := Finset.card_le_card (Cand_subset_union N)
  have u1 := Finset.card_union_le (Ksf N 3)
    (Ksf N 1 ∪ (Ksf N 2 ∪ (Ksf N 4 ∪ Knsf N)))
  have u2 := Finset.card_union_le (Ksf N 1)
    (Ksf N 2 ∪ (Ksf N 4 ∪ Knsf N))
  have u3 := Finset.card_union_le (Ksf N 2) (Ksf N 4 ∪ Knsf N)
  have u4 := Finset.card_union_le (Ksf N 4) (Knsf N)
  have hnat : (Ksf N 3 ∪ (Ksf N 1 ∪ (Ksf N 2 ∪ (Ksf N 4 ∪ Knsf N)))).card ≤
      (Ksf N 3).card + (Ksf N 1).card + (Ksf N 2).card +
        (Ksf N 4).card + (Knsf N).card := by
    have h1 : (Ksf N 3 ∪ (Ksf N 1 ∪ (Ksf N 2 ∪ (Ksf N 4 ∪ Knsf N)))).card ≤
        (Ksf N 3).card + (Ksf N 1 ∪ (Ksf N 2 ∪ (Ksf N 4 ∪ Knsf N))).card := u1
    have h2 : (Ksf N 1 ∪ (Ksf N 2 ∪ (Ksf N 4 ∪ Knsf N))).card ≤
        (Ksf N 1).card + (Ksf N 2 ∪ (Ksf N 4 ∪ Knsf N)).card := u2
    have h3 : (Ksf N 2 ∪ (Ksf N 4 ∪ Knsf N)).card ≤
        (Ksf N 2).card + (Ksf N 4 ∪ Knsf N).card := u3
    have h4 : (Ksf N 4 ∪ Knsf N).card ≤ (Ksf N 4).card + (Knsf N).card := u4
    omega
  exact_mod_cast (Nat.cast_le.mpr hsub).trans (Nat.cast_le.mpr hnat)

/-! ## 3. The five budgets -/

/-- The five quantitative inputs of the complement decomposition.

`total` is the lower bound for the full candidate set (the existing
`RoughFifthMass` gives it without the `localFactor`; the task needs the
`localFactor`-weighted form).  `one`, `two`, `four`, `nsf` are upper bounds for
the complementary classes.  `gap` is the only remaining numeric condition. -/
structure Budgets (N₀ : ℕ) (b a1 a2 a4 ansf : ℝ) : Prop where
  hb : 0 < b
  ha1 : 0 ≤ a1
  ha2 : 0 ≤ a2
  ha4 : 0 ≤ a4
  hansf : 0 ≤ ansf
  hN₀ : 4 ≤ N₀
  total : ∀ N : ℕ, N₀ ≤ N → Even N → b * scale N ≤ ((Cand N).card : ℝ)
  one : ∀ N : ℕ, N₀ ≤ N → Even N → ((Ksf N 1).card : ℝ) ≤ a1 * scale N
  two : ∀ N : ℕ, N₀ ≤ N → Even N → ((Ksf N 2).card : ℝ) ≤ a2 * scale N
  four : ∀ N : ℕ, N₀ ≤ N → Even N → ((Ksf N 4).card : ℝ) ≤ a4 * scale N
  nsf : ∀ N : ℕ, N₀ ≤ N → Even N → ((Knsf N).card : ℝ) ≤ ansf * scale N
  gap : a1 + a2 + a4 + ansf < b

private lemma one_le_prod_of_one_le (s : Finset ℕ) (f : ℕ → ℝ)
    (h : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact one_le_mul_of_one_le_of_one_le
        (h a (mem_insert_self a s))
        (ih (fun i hi => h i (mem_insert_of_mem hi)))

/-- The odd-prime correction product is at least one. -/
lemma one_le_localFactor (N : ℕ) : 1 ≤ localFactor N := by
  rw [localFactor]
  apply one_le_prod_of_one_le
  intro p hp
  have hp2 : 2 < p := (mem_filter.mp hp).2
  have hpos : (0:ℝ) < (p:ℝ) - 2 := by
    have : (2:ℝ) < (p:ℝ) := by exact_mod_cast hp2
    linarith
  rw [one_le_div hpos]
  have : (p:ℝ) - 2 ≤ (p:ℝ) - 1 := by linarith
  exact this

lemma scale_nonneg (N : ℕ) : 0 ≤ scale N := by
  rw [scale]
  apply div_nonneg (mul_nonneg _ (Nat.cast_nonneg N)) (sq_nonneg _)
  exact (zero_lt_one.trans_le (one_le_localFactor N)).le

/-! ## 4. Reduction: budgets ⇒ frozen statement -/

/-- **Main reduction.**  The five budgets imply the frozen statement, with
`c = b - (a₁ + a₂ + a₄ + a_nsf) > 0`. -/
theorem composite_mass_of_budgets
    (h : ∃ (N₀ : ℕ) (b a1 a2 a4 ansf : ℝ), Budgets N₀ b a1 a2 a4 ansf) :
    let C := fun n : ℕ => (Finset.range n).filter (fun p =>
      Nat.Prime p ∧ n < 3*p ∧ 3*p < 2*n ∧ 1 < n-p ∧ n < (n-p).minFac^5)
    let localFactor := fun n : ℕ =>
      ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ N₀, Even n →
      c*localFactor n*(n:ℝ)/(Real.log n)^2
        ≤ (((C n).filter (fun p => Squarefree (n-p) ∧
          ArithmeticFunction.cardFactors (n-p) = 3)).card:ℝ) := by
  obtain ⟨N₀, b, a1, a2, a4, ansf, hB⟩ := h
  refine ⟨b - (a1 + a2 + a4 + ansf), by linarith [hB.gap], N₀, hB.hN₀, ?_⟩
  intro N hN he
  have hcard := K3_lower_bound N
  have htot := hB.total N hN he
  have h1 := hB.one N hN he
  have h2 := hB.two N hN he
  have h4 := hB.four N hN he
  have hnsf := hB.nsf N hN he
  have hF := scale_nonneg N
  have hkey : (b - (a1 + a2 + a4 + ansf)) * scale N ≤
      ((Ksf N 3).card : ℝ) := by
    nlinarith
  calc (b - (a1 + a2 + a4 + ansf)) * localFactor N * (N:ℝ)/(Real.log N)^2
      = (b - (a1 + a2 + a4 + ansf)) * scale N := by
        rw [scale]; ring
    _ ≤ ((Ksf N 3).card : ℝ) := hkey

/-! ## 4b. Relative budgets (the formulation that matches the desk brief)

The F-normalised formulation above is *too strong* to be the natural target: it
forces the total lower bound `b` to exceed the true mass of the complementary
classes (`≈ 1.1 F`), i.e. it requires an 89 %-sharp total lower bound.  The
frozen task only asks for *some* `c > 0`, so it is enough to bound the
complementary classes **relative to the total candidate mass** and to keep any
positive lower bound for that mass.  This is the formulation in which the desk
brief says "the binary upper-bound sieve bounds `P/K`". -/

/-- Upper bounds for the complementary classes as fractions of `|C|`. -/
structure RelBudgets (N₀ : ℕ) (a1 a2 a4 ansf : ℝ) : Prop where
  ha1 : 0 ≤ a1
  ha2 : 0 ≤ a2
  ha4 : 0 ≤ a4
  hansf : 0 ≤ ansf
  hN₀ : 4 ≤ N₀
  one : ∀ N : ℕ, N₀ ≤ N → Even N → ((Ksf N 1).card : ℝ) ≤ a1 * ((Cand N).card : ℝ)
  two : ∀ N : ℕ, N₀ ≤ N → Even N → ((Ksf N 2).card : ℝ) ≤ a2 * ((Cand N).card : ℝ)
  four : ∀ N : ℕ, N₀ ≤ N → Even N → ((Ksf N 4).card : ℝ) ≤ a4 * ((Cand N).card : ℝ)
  nsf : ∀ N : ℕ, N₀ ≤ N → Even N → ((Knsf N).card : ℝ) ≤ ansf * ((Cand N).card : ℝ)
  gap : a1 + a2 + a4 + ansf < 1

/-- **Main reduction, relative form.**  A positive lower bound for the total
candidate mass plus relative upper bounds for the four complementary classes
imply the frozen statement, with `c = b * (1 - (a₁+a₂+a₄+a_nsf)) > 0`.  The
constant `b` may be arbitrarily small; the *shape* constants are what matter. -/
theorem composite_mass_of_rel_budgets
    (hTotal : ∃ b : ℝ, 0 < b ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      b * localFactor N * (N:ℝ)/(Real.log N)^2 ≤ ((Cand N).card : ℝ))
    (hRel : ∃ (N₀ : ℕ) (a1 a2 a4 ansf : ℝ), RelBudgets N₀ a1 a2 a4 ansf) :
    let C := fun n : ℕ => (Finset.range n).filter (fun p =>
      Nat.Prime p ∧ n < 3*p ∧ 3*p < 2*n ∧ 1 < n-p ∧ n < (n-p).minFac^5)
    let localFactor := fun n : ℕ =>
      ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ N₀, Even n →
      c*localFactor n*(n:ℝ)/(Real.log n)^2
        ≤ (((C n).filter (fun p => Squarefree (n-p) ∧
          ArithmeticFunction.cardFactors (n-p) = 3)).card:ℝ) := by
  obtain ⟨b, hb, N₁, hT⟩ := hTotal
  obtain ⟨N₂, a1, a2, a4, ansf, hR⟩ := hRel
  have hrel : (0:ℝ) < 1 - (a1 + a2 + a4 + ansf) := by linarith [hR.gap]
  refine ⟨b * (1 - (a1 + a2 + a4 + ansf)), by positivity, max N₁ N₂,
    hR.hN₀.trans (le_max_right _ _), ?_⟩
  intro N hN he
  have hN₁ : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN₂ : N₂ ≤ N := le_trans (le_max_right _ _) hN
  have hcard := K3_lower_bound N
  have htot := hT N hN₁ he
  have h1 := hR.one N hN₂ he
  have h2 := hR.two N hN₂ he
  have h4 := hR.four N hN₂ he
  have hnsf := hR.nsf N hN₂ he
  have hsum : ((Ksf N 1).card : ℝ) + ((Ksf N 2).card : ℝ) +
        ((Ksf N 4).card : ℝ) + ((Knsf N).card : ℝ) ≤
      (a1 + a2 + a4 + ansf) * ((Cand N).card : ℝ) := by
    have h := add_le_add (add_le_add (add_le_add h1 h2) h4) hnsf
    calc ((Ksf N 1).card : ℝ) + ((Ksf N 2).card : ℝ) +
          ((Ksf N 4).card : ℝ) + ((Knsf N).card : ℝ)
        ≤ a1 * ((Cand N).card : ℝ) + a2 * ((Cand N).card : ℝ) +
            a4 * ((Cand N).card : ℝ) + ansf * ((Cand N).card : ℝ) := h
      _ = (a1 + a2 + a4 + ansf) * ((Cand N).card : ℝ) := by ring
  have hK3 : (1 - (a1 + a2 + a4 + ansf)) * ((Cand N).card : ℝ) ≤
      ((Ksf N 3).card : ℝ) := by
    linarith
  have hstep : (1 - (a1 + a2 + a4 + ansf)) *
        (b * localFactor N * (N:ℝ)/(Real.log N)^2) ≤ ((Ksf N 3).card : ℝ) :=
    (mul_le_mul_of_nonneg_left htot hrel.le).trans hK3
  calc (b * (1 - (a1 + a2 + a4 + ansf))) * localFactor N * (N:ℝ)/(Real.log N)^2
      = (1 - (a1 + a2 + a4 + ansf)) * (b * localFactor N * (N:ℝ)/(Real.log N)^2) := by
        ring
    _ ≤ ((Ksf N 3).card : ℝ) := hstep

/-! ## 5. Numerical side condition is satisfiable

The gap condition is not vacuous: e.g. `b = 1/2`, `a₁ = 1/8`, `a₂ = 1/8`,
`a₄ = 1/16`, `a_nsf = 1/32` leave `c = 5/32`.  (These are *illustrative*;
the real budgets must come from the sieve.  See the report for the numerical
fact that the *true* values leave only a `≈10 %` window.) -/

example : (0:ℝ) < 1/2 - (1/8 + 1/8 + 1/16 + 1/32) := by norm_num

/-- A corollary with explicit (illustrative) constants: if the five budgets
hold with these values, then the frozen statement holds with `c = 5/32`. -/
theorem composite_mass_of_explicit_budgets
    (h : ∃ N₀ : ℕ, Budgets N₀ (1/2) (1/8) (1/8) (1/16) (1/32)) :
    let C := fun n : ℕ => (Finset.range n).filter (fun p =>
      Nat.Prime p ∧ n < 3*p ∧ 3*p < 2*n ∧ 1 < n-p ∧ n < (n-p).minFac^5)
    let localFactor := fun n : ℕ =>
      ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ N₀, Even n →
      c*localFactor n*(n:ℝ)/(Real.log n)^2
        ≤ (((C n).filter (fun p => Squarefree (n-p) ∧
          ArithmeticFunction.cardFactors (n-p) = 3)).card:ℝ) :=
  composite_mass_of_budgets ⟨_, 1/2, 1/8, 1/8, 1/16, 1/32, h.choose_spec⟩

end RoughFifthLowerSieve
