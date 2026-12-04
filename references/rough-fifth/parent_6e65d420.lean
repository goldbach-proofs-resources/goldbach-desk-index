/-
Assembly for L-goldbach-cut-6e65d420c1e68e9dd463fe4e (2439 points).

Parent statement = union of its two cut premises:
  child1 : Task2854c0f49f87313e15d29682  (finite range, x2 <= 10^6, ALREADY PROVED on main)
  child2 : Task3646dad1a91d4eaf8cc07379  (large range, 10^6 < x2)
The two set bodies are alpha-equivalent, so `exact` on the child statements works.
-/
import Conjectures.Cuts.Task2854c0f49f87313e15d29682
import Conjectures.Cuts.Task3646dad1a91d4eaf8cc07379

theorem Conjectures.Cuts.Task6e65d420c1e68e9dd463fe4e :
    ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 →
      ↑{x5 ∈ {x5 ∈ Finset.range x2 | Nat.Prime x5 ∧ x2 < (3 : ℕ) * x5 ∧
            (3 : ℕ) * x5 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x5 ∧
            x2 < (x2 - x5).minFac ^ (5 : ℕ)} |
          ArithmeticFunction.cardFactors (x2 - x5) = (3 : ℕ) ∧ Squarefree (x2 - x5)}.card
        ≤ (19 / 100 : ℝ) *
          ↑{x5 ∈ Finset.range x2 | Nat.Prime x5 ∧ x2 < (3 : ℕ) * x5 ∧
            (3 : ℕ) * x5 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x5 ∧
            x2 < (x2 - x5).minFac ^ (5 : ℕ)}.card := by
  obtain ⟨a, ha⟩ := Conjectures.Cuts.Task2854c0f49f87313e15d29682
  obtain ⟨b, hb⟩ := Conjectures.Cuts.Task3646dad1a91d4eaf8cc07379
  refine ⟨max a b, fun x hx he => ?_⟩
  by_cases h : x ≤ 1000000
  · exact ha x (le_trans (le_max_left a b) hx) h he
  · exact hb x (le_trans (le_max_right a b) hx) (by omega) he
