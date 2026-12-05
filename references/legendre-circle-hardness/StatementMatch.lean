/-
  StatementMatch.lean

  Check that the `CentralGain` / `PeripheralLoss` definitions used in
  `CentralGainHardness.lean` are *definitionally the same propositions* as the
  frozen task statements served by the platform API.
-/
import CentralGainHardness

open LegendreCircleHardness

/-- The frozen `L-legendre-circle-central-gain` statement, verbatim from the API. -/
example : CentralGain ↔ (by
  classical
  exact
    let w : ℕ → ℝ := fun m : ℕ => if m.Prime then Real.log (m : ℝ) else 0
    let F (n : ℕ) (t : ℝ) : ℂ :=
      ∑ m ∈ Finset.Icc 1 (2 * n ^ 2),
        (w m : ℂ) * Complex.exp (((2 * Real.pi * (m : ℝ) * t : ℝ) : ℂ) * Complex.I)
    let D (n : ℕ) (t : ℝ) : ℂ :=
      ∑ m ∈ Finset.Ioc (n ^ 2) (n ^ 2 + 2 * n),
        Complex.exp (((-2 * Real.pi * (m : ℝ) * t : ℝ) : ℂ) * Complex.I)
    let f (n : ℕ) (t : ℝ) : ℝ := (F n t * D n t).re
    ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N, (3 / 2 : ℝ) * n ≤
      ∫ t in -(1 / (n : ℝ))..(1 / (n : ℝ)), f n t) := Iff.rfl

/-- The frozen `L-legendre-circle-peripheral-loss` statement, verbatim from the API. -/
example : PeripheralLoss ↔ (by
  classical
  exact
    let w : ℕ → ℝ := fun m : ℕ => if m.Prime then Real.log (m : ℝ) else 0
    let F (n : ℕ) (t : ℝ) : ℂ :=
      ∑ m ∈ Finset.Icc 1 (2 * n ^ 2),
        (w m : ℂ) * Complex.exp (((2 * Real.pi * (m : ℝ) * t : ℝ) : ℂ) * Complex.I)
    let D (n : ℕ) (t : ℝ) : ℂ :=
      ∑ m ∈ Finset.Ioc (n ^ 2) (n ^ 2 + 2 * n),
        Complex.exp (((-2 * Real.pi * (m : ℝ) * t : ℝ) : ℂ) * Complex.I)
    let f (n : ℕ) (t : ℝ) : ℝ := (F n t * D n t).re
    ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N, -(n : ℝ) ≤
      (∫ t in (-1/2 : ℝ)..(-(1 / (n : ℝ))), f n t) +
        (∫ t in (1 / (n : ℝ))..(1/2 : ℝ), f n t)) := Iff.rfl
