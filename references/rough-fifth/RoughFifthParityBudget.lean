import Mathlib
import Conjectures.Goldbach.RoughFifthBridge

/-!
Parity budget for the central fifth-rough Goldbach candidates.

This module isolates, in reusable form, the arithmetic content of the cut family
`rough-fifth-parity`: the exact decomposition of the candidate count by the number
of prime factors of the complement, and the consequence that any upper bound for
the three-factor count which leaves room below one half forces a positive number
of genuine Goldbach representations.

The only unproved inputs are the explicit hypotheses of the final theorems;
everything else is derived from `Conjectures.Goldbach.RoughFifthBridge` and Mathlib.
-/

open Finset
open scoped BigOperators

namespace Conjectures.Goldbach.ParityBudget

/-- The central fifth-rough candidate set of an even target `N`: primes in the open
central third whose complement is at least two and has no prime factor below the
fifth root of `N`. -/
def Cand (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter
    (fun p => Nat.Prime p ∧ N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p ∧ N < (N - p).minFac ^ 5)

/-- Candidates whose complement is prime. -/
def Cprime (N : ℕ) : Finset ℕ := (Cand N).filter (fun p => Nat.Prime (N - p))

/-- Candidates whose complement has exactly `k` prime factors, counted with multiplicity. -/
def Ck (N k : ℕ) : Finset ℕ :=
  (Cand N).filter (fun p => ArithmeticFunction.cardFactors (N - p) = k)

/-- Candidates whose complement has exactly three prime factors and is squarefree. -/
def C3sf (N : ℕ) : Finset ℕ :=
  (Cand N).filter (fun p => ArithmeticFunction.cardFactors (N - p) = 3 ∧ Squarefree (N - p))

/-- Candidates whose complement is not squarefree. -/
def Cnsf (N : ℕ) : Finset ℕ := (Cand N).filter (fun p => ¬ Squarefree (N - p))

/-- The Liouville sum over the candidate set. -/
noncomputable def lamSum (N : ℕ) : ℝ :=
  (Cand N).sum (fun p => (ArithmeticFunction.liouville (N - p) : ℝ))

/-- The exact parity identity: twice the number of prime complements equals the
candidate count, minus the Liouville sum, minus twice the three-factor count. -/
theorem bridge_identity (N : ℕ) :
    2 * ((Cprime N).card : ℝ) =
      ((Cand N).card : ℝ) - lamSum N - 2 * ((Ck N 3).card : ℝ) := by
  have h := Conjectures.Goldbach.RoughFifthBridge
  dsimp only at h
  simpa only [Cand, Cprime, Ck, lamSum] using h N

/-- Every candidate complement has a prime factor. -/
theorem one_le_cardFactors {N p : ℕ} (hp : p ∈ Cand N) :
    1 ≤ ArithmeticFunction.cardFactors (N - p) := by
  obtain ⟨-, -, -, -, hm1, -⟩ := Finset.mem_filter.mp hp
  exact ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hm1

/-- Every candidate complement has at most four prime factors. -/
theorem cardFactors_le_four {N p : ℕ} (hp : p ∈ Cand N) :
    ArithmeticFunction.cardFactors (N - p) ≤ 4 := by
  obtain ⟨-, hpP, -, -, hm1, hm5⟩ := Finset.mem_filter.mp hp
  have hpN : p < N := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
  have hpos : 0 < p := hpP.pos
  exact Conjectures.Goldbach.RoughFifthBridge_aux.cardFactors_le_four (N - p) N hm1 (by omega) hm5

/-- The prime-factor count is one exactly for the prime complements. -/
theorem cardFactors_eq_one_iff {N p : ℕ} (hp : p ∈ Cand N) :
    ArithmeticFunction.cardFactors (N - p) = 1 ↔ Nat.Prime (N - p) := by
  obtain ⟨-, -, -, -, hm1, -⟩ := Finset.mem_filter.mp hp
  exact ArithmeticFunction.cardFactors_eq_one_iff_prime

/-- The candidate set splits into the prime-complement part and three parts carrying
two, three or four prime factors. -/
theorem partition_bound (N : ℕ) :
    ((Cand N).card : ℝ) ≤ ((Cprime N).card : ℝ) + ((Ck N 2).card : ℝ) +
      ((Ck N 3).card : ℝ) + ((Ck N 4).card : ℝ) := by
  have hsplit : (Cprime N).card +
      ((Cand N).filter (fun p => ¬ Nat.Prime (N - p))).card = (Cand N).card :=
    Finset.card_filter_add_card_filter_not (s := Cand N) (p := fun p => Nat.Prime (N - p))
  have hsub : ((Cand N).filter (fun p => ¬ Nat.Prime (N - p))) ⊆
      (Ck N 2) ∪ ((Ck N 3) ∪ (Ck N 4)) := by
    intro p hp
    obtain ⟨hpC, hnp⟩ := Finset.mem_filter.mp hp
    have hk := one_le_cardFactors hpC
    have hk4 := cardFactors_le_four hpC
    have hk1 : ArithmeticFunction.cardFactors (N - p) ≠ 1 := by
      intro h1
      exact hnp ((cardFactors_eq_one_iff hpC).mp h1)
    have hd : p ∈ Ck N 2 ∨ p ∈ Ck N 3 ∨ p ∈ Ck N 4 := by
      rcases Nat.lt_or_ge 2 (ArithmeticFunction.cardFactors (N - p)) with h2 | h2
      · rcases Nat.lt_or_ge 3 (ArithmeticFunction.cardFactors (N - p)) with h3 | h3
        · rcases Nat.lt_or_ge 4 (ArithmeticFunction.cardFactors (N - p)) with h4 | h4
          · omega
          · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hpC, by omega⟩))
        · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hpC, by omega⟩))
      · exact Or.inl (Finset.mem_filter.mpr ⟨hpC, by omega⟩)
    simpa only [Finset.mem_union] using hd
  have hcard := Finset.card_le_card hsub
  have hstep1 : ((Ck N 2) ∪ ((Ck N 3) ∪ (Ck N 4))).card ≤
      (Ck N 2).card + ((Ck N 3) ∪ (Ck N 4)).card := Finset.card_union_le _ _
  have hstep2 : ((Ck N 3) ∪ (Ck N 4)).card ≤ (Ck N 3).card + (Ck N 4).card :=
    Finset.card_union_le _ _
  have hcast : ((Cprime N).card : ℝ) +
      (((Cand N).filter (fun p => ¬ Nat.Prime (N - p))).card : ℝ) = ((Cand N).card : ℝ) := by
    rw [← hsplit]
    push_cast
    ring
  have hcard' : (((Cand N).filter (fun p => ¬ Nat.Prime (N - p))).card : ℝ) ≤
      ((Ck N 2).card : ℝ) + ((Ck N 3).card : ℝ) + ((Ck N 4).card : ℝ) := by
    have h3 : (((Ck N 2) ∪ ((Ck N 3) ∪ (Ck N 4))).card : ℝ) ≤
        ((Ck N 2).card : ℝ) + ((Ck N 3).card : ℝ) + ((Ck N 4).card : ℝ) := by
      have h1 : (((Ck N 2) ∪ ((Ck N 3) ∪ (Ck N 4))).card : ℝ) ≤
          ((Ck N 2).card : ℝ) + (((Ck N 3) ∪ (Ck N 4)).card : ℝ) := by exact_mod_cast hstep1
      have h2 : (((Ck N 3) ∪ (Ck N 4)).card : ℝ) ≤ ((Ck N 3).card : ℝ) + ((Ck N 4).card : ℝ) := by
        exact_mod_cast hstep2
      linarith only [h1, h2]
    exact (Nat.cast_le.mpr hcard).trans h3
  linarith only [hcast, hcard']

/-- Main quantitative statement: if the three-factor count is at most `c` times the
candidate count with `2 c + 1 / 2 < 1`, and the Liouville sum is at most half the
candidate count, then the target has a Goldbach representation. -/
theorem goldbach_of_three_factor_budget (N : ℕ) (c : ℝ) (hc : 2 * c + 1 / 2 < 1)
    (hpos : 0 < (Cand N).card)
    (h3 : ((Ck N 3).card : ℝ) ≤ c * ((Cand N).card : ℝ))
    (hlam : lamSum N ≤ (1 / 2) * ((Cand N).card : ℝ)) :
    ∃ p, Nat.Prime p ∧ Nat.Prime (N - p) := by
  have hb := bridge_identity N
  have hC : (0 : ℝ) < ((Cand N).card : ℝ) := by exact_mod_cast hpos
  have h2 : (0 : ℝ) < ((Cprime N).card : ℝ) := by
    nlinarith only [hb, h3, hlam, hC, hc]
  have hpos' : 0 < (Cprime N).card := by exact_mod_cast h2
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos'
  obtain ⟨hpC, hpprime⟩ := Finset.mem_filter.mp hp
  obtain ⟨-, hpP, -, -, -, -⟩ := Finset.mem_filter.mp hpC
  exact ⟨p, hpP, hpprime⟩

/-- The same statement in the shape of the frozen cut tasks: the bound is imposed on
the squarefree three-factor part, plus a separate bound for the non-squarefree
candidates. -/
theorem goldbach_of_task_shape (N : ℕ) (c eta : ℝ) (hc : 2 * (c + eta) + 1 / 2 < 1)
    (hpos : 0 < (Cand N).card)
    (h3 : ((C3sf N).card : ℝ) ≤ c * ((Cand N).card : ℝ))
    (hnsf : ((Cnsf N).card : ℝ) ≤ eta * ((Cand N).card : ℝ))
    (hlam : lamSum N ≤ (1 / 2) * ((Cand N).card : ℝ)) :
    ∃ p, Nat.Prime p ∧ Nat.Prime (N - p) := by
  refine goldbach_of_three_factor_budget N (c + eta) hc hpos ?_ hlam
  have hsub : Ck N 3 ⊆ C3sf N ∪ Cnsf N := by
    intro p hp
    obtain ⟨hpC, hk⟩ := Finset.mem_filter.mp hp
    by_cases hsf : Squarefree (N - p)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpC, ⟨hk, hsf⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpC, hsf⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (s := C3sf N) (t := Cnsf N)
  have hcast : ((Ck N 3).card : ℝ) ≤ ((C3sf N).card : ℝ) + ((Cnsf N).card : ℝ) := by
    have h3' : ((Ck N 3).card : ℝ) ≤ (((C3sf N) ∪ (Cnsf N)).card : ℝ) := by exact_mod_cast h1
    have h4' : ((((C3sf N) ∪ (Cnsf N)).card : ℝ)) ≤ ((C3sf N).card : ℝ) + ((Cnsf N).card : ℝ) := by
      exact_mod_cast h2
    linarith only [h3', h4']
  nlinarith only [hcast, h3, hnsf]

/-- Tripod form: the two-factor, three-factor and four-factor upper bounds together
(their constants summing below one) already force a Goldbach representation. -/
theorem goldbach_of_tripod (N : ℕ) (hpos : 0 < (Cand N).card)
    (h2 : ((Ck N 2).card : ℝ) ≤ (39 / 100) * ((Cand N).card : ℝ))
    (h3 : ((Ck N 3).card : ℝ) ≤ (19 / 100) * ((Cand N).card : ℝ))
    (h4 : ((Ck N 4).card : ℝ) ≤ (5 / 100) * ((Cand N).card : ℝ)) :
    ∃ p, Nat.Prime p ∧ Nat.Prime (N - p) := by
  have hpart := partition_bound N
  have hC : (0 : ℝ) < ((Cand N).card : ℝ) := by exact_mod_cast hpos
  have h1 : (0 : ℝ) < ((Cprime N).card : ℝ) := by nlinarith only [hpart, h2, h3, h4, hC]
  have hpos' : 0 < (Cprime N).card := by exact_mod_cast h1
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos'
  obtain ⟨hpC, hpprime⟩ := Finset.mem_filter.mp hp
  obtain ⟨-, hpP, -, -, -, -⟩ := Finset.mem_filter.mp hpC
  exact ⟨p, hpP, hpprime⟩

/-- Quantitative lower bound on the number of Goldbach representations: the
prime-complement count is at least `1/4 - c` times the candidate count. -/
theorem prime_complement_lower (N : ℕ) (c : ℝ)
    (h3 : ((Ck N 3).card : ℝ) ≤ c * ((Cand N).card : ℝ))
    (hlam : lamSum N ≤ (1 / 2) * ((Cand N).card : ℝ)) :
    ((Cprime N).card : ℝ) ≥ (1 / 4 - c) * ((Cand N).card : ℝ) := by
  have hb := bridge_identity N
  nlinarith only [hb, h3, hlam]

end Conjectures.Goldbach.ParityBudget
