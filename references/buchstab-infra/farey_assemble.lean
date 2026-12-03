import Mathlib
import Conjectures.Goldbach.FareyInitialSieveLower
import Scratch.buchstab_infra

open Finset

/-!
# End-to-end assembly for the middle-window lower sieve

Everything here is glue on top of `Scratch.buchstab_infra` (Buchstab decomposition, additive form)
and the proved `FareyBrun.initial_sieve`.  The only missing input is `P2` (the Buchstab-sum budget),
taken as an explicit hypothesis, stated **uniformly in `z₀`** so that a single `P2` serves both
`z₀ = 1` and `z₀ = cut n U₀`.
-/

namespace FareyAssemble

/-- The shallow level `cut n U` is at least `1` (for `n ≥ 1`, `U ≥ 1`). -/
theorem one_le_cut_of_pos {n U : ℕ} (hn : 1 ≤ n) (hU : 0 < U) : 1 ≤ FareyBrun.cut n U := by
  have hUpos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU
  have hpow : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (U : ℝ)) := by
    have h0 : (n : ℝ) ^ (0 : ℝ) = 1 := Real.rpow_zero _
    rw [← h0]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (le_of_lt (by positivity))
  have hfl : (1 : ℕ) ≤ ⌊(n : ℝ) ^ ((1 : ℝ) / (U : ℝ))⌋₊ := by
    have := Nat.floor_mono hpow
    simpa using this
  simpa [FareyBrun.cut] using hfl

/-- `cut n U ≤ cut n 3` for `U ≥ 3`. -/
theorem cut_le_cut_three {n U : ℕ} (hn : 1 ≤ n) (hU : 3 ≤ U) : FareyBrun.cut n U ≤ FareyBrun.cut n 3 :=
  FareyBrun.cut_anti hn (by norm_num) hU

/-- **General assembly.** For any shallow level `1 ≤ z₀ ≤ cut n 3`, the shallow lower bound
    plus the Buchstab budget at `z₀` give the middle-window lower sieve. -/
theorem sift_cut3_of_budget_gen {n z₀ : ℕ} (hn : 64 ≤ n) (hz₀ : 1 ≤ z₀)
    (hz₀z : z₀ ≤ FareyBrun.cut n 3)
    (P1 : FareyBrun.mainTerm n z₀ - FareyBrun.mainTerm n n.sqrt / 8 ≤ (FareyBrun.sift n z₀ : ℝ))
    (P2 : ((∑ p ∈ (FareyBrun.good n (FareyBrun.cut n 3)) \ (FareyBrun.good n z₀),
        2 * FareyBrun.hitLeft n p : ℕ) : ℝ)
      ≤ FareyBrun.mainTerm n z₀ - FareyBrun.mainTerm n (FareyBrun.cut n 3)) :
    FareyBrun.mainTerm n (FareyBrun.cut n 3) - FareyBrun.mainTerm n n.sqrt / 8
      ≤ (FareyBrun.sift n (FareyBrun.cut n 3) : ℝ) := by
  have hsum : (∑ p ∈ (FareyBrun.good n (FareyBrun.cut n 3)) \ (FareyBrun.good n z₀),
        FareyBrun.hitExact n p)
      = ∑ p ∈ (FareyBrun.good n (FareyBrun.cut n 3)) \ (FareyBrun.good n z₀),
          2 * FareyBrun.hitLeft n p :=
    Finset.sum_congr rfl (fun p hp => FareyBrun.hitExact_eq_two_mul_left hn (mem_sdiff.mp hp).1)
  have hbase := FareyBrun.sift_add_buchstab hn hz₀z
  rw [hsum] at hbase
  have hadd : (FareyBrun.sift n (FareyBrun.cut n 3) : ℝ)
      + ((∑ p ∈ (FareyBrun.good n (FareyBrun.cut n 3)) \ (FareyBrun.good n z₀),
          2 * FareyBrun.hitLeft n p : ℕ) : ℝ)
      = (FareyBrun.sift n z₀ : ℝ) := by
    rw [← Nat.cast_add, hbase]
  linarith

/-- **The end-to-end assembly.** `initial_sieve` (proved) supplies the shallow start at
    `z₀ = cut n U₀`; a single `P2`, uniform in `z₀`, then gives the frozen task's inequality. -/
theorem sift_cut3_of_uniform_budget
    (hP2 : ∀ (n : ℕ), 64 ≤ n → ∀ z₀ : ℕ, 1 ≤ z₀ → z₀ ≤ FareyBrun.cut n 3 →
      ((∑ p ∈ (FareyBrun.good n (FareyBrun.cut n 3)) \ (FareyBrun.good n z₀),
        2 * FareyBrun.hitLeft n p : ℕ) : ℝ)
        ≤ FareyBrun.mainTerm n z₀ - FareyBrun.mainTerm n (FareyBrun.cut n 3)) :
    ∃ N₀ : ℕ, 64 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n → Even n →
      FareyBrun.mainTerm n (FareyBrun.cut n 3) - FareyBrun.mainTerm n n.sqrt / 8
        ≤ (FareyBrun.sift n (FareyBrun.cut n 3) : ℝ) := by
  obtain ⟨U₀, hU₀, hUall⟩ := FareyBrun.initial_sieve
  obtain ⟨N₁, hN₁, hN⟩ := hUall U₀ le_rfl
  refine ⟨N₁, hN₁, fun n hn he => ?_⟩
  have h64 : 64 ≤ n := le_trans hN₁ hn
  have hUpos : 0 < U₀ := by omega
  exact sift_cut3_of_budget_gen h64 (one_le_cut_of_pos (by omega) hUpos)
    (cut_le_cut_three (by omega) (by omega)) (hN n hn he) (hP2 n h64 (FareyBrun.cut n U₀) (one_le_cut_of_pos (by omega) hUpos) (cut_le_cut_three (by omega) (by omega)))

end FareyAssemble
