import Mathlib

/-!
# `RingMaskSix`: the 4-sheet ring mask has at most 6 points

Skeleton for the barrier theorem behind `NTIL-RESEARCH.md` §3.3.
Target: `Conjectures/NoThreeInLine/RingMaskSix.lean` in the proof repo.
Dependencies: `Mathlib` only (the ring count/upper-bound interfaces live in
`Conjectures/NoThreeInLine/RingUpperBound.lean`, to be written).
Not expected to compile as-is; `primDir` is a placeholder for the sign/gcd
normalisation already used in `FoldOptimalityAttained.lean` (`det3i`).
-/

namespace Conjectures.NoThreeInLine

/-- Admissible sheet directions: `a+b` even and `-a/b ∈ ⟨-1,3⟩`
(ratios `±1, ±3, ±1/3`), including the two axial classes. -/
def admDir : Finset (ℤ × ℤ) :=
  {(1,0),(0,1),(1,1),(1,-1),(3,1),(3,-1),(1,3),(1,-3)}

/-- Primitive direction of `b - a` in the `4 × 4` sheet grid (placeholder). -/
def primDir (a b : Fin 4 × Fin 4) : ℤ × ℤ :=
  let dx : ℤ := (b.1 : ℤ) - (a.1 : ℤ)
  let dy : ℤ := (b.2 : ℤ) - (a.2 : ℤ)
  let g : ℤ := (Int.gcd dx dy : ℤ)
  (dx / g, dy / g)

/-- A fibre mask is admissible if all pair directions are admissible and the
mask itself is a cap (no three collinear sheets). -/
def MaskOK (M : Finset (Fin 4 × Fin 4)) : Prop :=
  (∀ a ∈ M, ∀ b ∈ M, a ≠ b → primDir a b ∈ admDir) ∧
  (∀ a ∈ M, ∀ b ∈ M, ∀ c ∈ M, a ≠ b → b ≠ c → a ≠ c →
    ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) ≠
      ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ)))

/-- Finite barrier: every admissible `4 × 4` mask has at most 6 points.
`M0 = {00,02,13,20,31,33}` attains 6, so this is sharp. -/
theorem ring_mask_four :
    ∀ M ∈ (Finset.univ : Finset (Fin 4 × Fin 4)).powerset, MaskOK M → M.card ≤ 6 := by
  native_decide

/-- Interface for the counting half (to be proved in `RingUpperBound.lean`):
a ring on side `k*p` with mask `M` has `|M| * (p-1)` points and, if `M = M0`
or `M1`, no three are collinear.  Density is `|M| / k`, hence `≤ 6/k`. -/
theorem ring_density_le (k p : ℕ) (hp : Nat.Prime p) (M : Finset (Fin k × Fin k))
    (hM : M.card ≤ 6) : M.card * (p - 1) ≤ 6 * (p - 1) := by
  exact Nat.mul_le_mul_right _ hM

end Conjectures.NoThreeInLine
