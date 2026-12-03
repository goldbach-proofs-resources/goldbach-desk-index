import Mathlib
import Conjectures.Goldbach.FareyInitialSieveLower

open Finset

namespace FareyU3Tail

/-- The single missing theorem: `initial_sieve` specialised at `U = 3`.
    Not proved here; taken as an explicit hypothesis so that everything below
    is unconditional glue with no gaps. -/
def CubeClaim : Prop :=
  ∃ N₀ : ℕ, 64 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n → Even n →
    FareyBrun.mainTerm n (FareyBrun.cut n 3) - FareyBrun.mainTerm n n.sqrt / 8
      ≤ (FareyBrun.sift n (FareyBrun.cut n 3) : ℝ)

/-- I3: the statement's `⌊n^(1/3)⌋₊` is `cut n 3`. -/
theorem cut_three_eq (n : ℕ) : FareyBrun.cut n 3 = ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ := by
  simp only [FareyBrun.cut]
  norm_num

/-- I3b: the statement's `x3` (literal product form) is `mainTerm`. -/
theorem mainTerm_bridge (n z : ℕ) :
    (↑(Finset.Icc ((n + 2) / 3) ((2 : ℕ) * n / 3)).card : ℝ) * (↑n.totient : ℝ) / (↑n : ℝ)
        * ∏ p ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) z) with ¬p ∣ n,
            ((1 : ℝ) - (2 : ℝ) / (↑p : ℝ))
      = FareyBrun.mainTerm n z := by
  simp only [FareyBrun.mainTerm, FareyBrun.scale, FareyBrun.good, FareyBrun.primes,
    FareyBrun.window]

/-- I3c: the statement's `x4` (literal filter-card) is `sift`. -/
theorem sift_bridge (n z : ℕ) :
    ({u ∈ Finset.Icc ((n + 2) / 3) ((2 : ℕ) * n / 3) |
        u.Coprime n ∧ z < (u * (n - u)).minFac}.card)
      = FareyBrun.sift n z := by
  simp only [FareyBrun.sift, FareyBrun.window]

/-- P2 main chain: the frozen task statement follows mechanically from `CubeClaim`.
    The only additions are the `10^6 < n` threshold and the `∃ x7` witness. -/
theorem task_of_cube (h : CubeClaim) :
    ∃ x7 : ℕ, 64 ≤ x7 ∧ ∀ x8 : ℕ, x7 ≤ x8 → 10 ^ 6 < x8 → Even x8 →
      FareyBrun.mainTerm x8 (FareyBrun.cut x8 3) - FareyBrun.mainTerm x8 x8.sqrt / 8
        ≤ (FareyBrun.sift x8 (FareyBrun.cut x8 3) : ℝ) := by
  obtain ⟨N₀, hN₀, hN⟩ := h
  exact ⟨max N₀ 64, le_max_right N₀ 64,
    fun n hn _ he => hN n (le_trans (le_max_left N₀ 64) hn) he⟩

end FareyU3Tail
