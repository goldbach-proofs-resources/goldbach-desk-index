import Mathlib
import Conjectures.Goldbach.FareyInitialSieveLower
import Scratch.buchstab_infra
import Scratch.farey_assemble

open Finset

/-!
# 对桩层：冻结任务陈述 ⟸ `hP2`（唯一的实质缺口）

`hP2` 是 κ = 2、筛级 `s = 3` 的**下界筛**（Buchstab 求和上界）。本文件把「任务」机检地归约到它：
除 `hP2` 之外没有任何前提，`initial_sieve`（已证，`U ≥ 4096`）提供浅筛起点。

三处对桩（全部已验证过）：
* `cut_three_eq`：桩里的 `⌊n^(1/3)⌋₊` 就是 `FareyBrun.cut n 3`；
* `mainTerm_bridge`：桩 `x3` 的逐字乘积形 = `FareyBrun.mainTerm`；
* `sift_bridge`：桩 `x4` 的逐字 filter-card 形 = `FareyBrun.sift`。
-/

namespace FareyTask

/-- 桩 `x5 n = ⌊n^(1/3)⌋₊` 就是 `FareyBrun.cut n 3`。 -/
theorem cut_three_eq (n : ℕ) : FareyBrun.cut n 3 = ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ := by
  simp only [FareyBrun.cut]
  norm_num

/-- 桩 `x3` 的逐字乘积形 = `FareyBrun.mainTerm`。 -/
theorem mainTerm_bridge (n z : ℕ) :
    (↑(Finset.Icc ((n + 2) / 3) ((2 : ℕ) * n / 3)).card : ℝ) * (↑n.totient : ℝ) / (↑n : ℝ)
        * ∏ p ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) z) with ¬p ∣ n,
            ((1 : ℝ) - (2 : ℝ) / (↑p : ℝ))
      = FareyBrun.mainTerm n z := by
  simp only [FareyBrun.mainTerm, FareyBrun.scale, FareyBrun.good, FareyBrun.primes,
    FareyBrun.window]

/-- 桩 `x4` 的逐字 filter-card 形 = `FareyBrun.sift`。 -/
theorem sift_bridge (n z : ℕ) :
    ({u ∈ Finset.Icc ((n + 2) / 3) ((2 : ℕ) * n / 3) |
        u.Coprime n ∧ z < (u * (n - u)).minFac}.card)
      = FareyBrun.sift n z := by
  simp only [FareyBrun.sift, FareyBrun.window]

/-- **`hP2` 契约**（逐字；这是全链唯一的实质缺口）。 -/
def HP2 : Prop :=
  ∀ (n : ℕ), 64 ≤ n → ∀ z₀ : ℕ, 1 ≤ z₀ → z₀ ≤ FareyBrun.cut n 3 →
    ((∑ p ∈ (FareyBrun.good n (FareyBrun.cut n 3)) \ (FareyBrun.good n z₀),
      2 * FareyBrun.hitLeft n p : ℕ) : ℝ)
      ≤ FareyBrun.mainTerm n z₀ - FareyBrun.mainTerm n (FareyBrun.cut n 3)

/-- **对桩定理。** 冻结任务陈述（`x1 … x6` 逐字内联）由 `hP2` 得出；无其它前提。 -/
theorem task_of_uniform_budget (hP2 : HP2) :
    have x1 : ℕ → Finset ℕ :=
      fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ))
    have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2)
    have x3 : ℕ → ℕ → ℝ := fun (x3 x4 : ℕ) =>
      (↑(x1 x3).card : ℝ) * (↑x3.totient : ℝ) / (↑x3 : ℝ)
        * ∏ x5 ∈ x2 x4 with ¬x5 ∣ x3, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ))
    have x4 : ℕ → ℕ → ℕ := fun (x4 x5 : ℕ) =>
      {x6 ∈ x1 x4 | x6.Coprime x4 ∧ x5 < (x6 * (x4 - x6)).minFac}.card
    have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (1 / 3 : ℝ)⌋₊
    have x6 : ℕ → ℕ := Nat.sqrt
    ∃ (x7 : ℕ), (64 : ℕ) ≤ x7 ∧ ∀ (x8 : ℕ), x7 ≤ x8 → (10 : ℕ) ^ (6 : ℕ) < x8 → Even x8 →
      x3 x8 (x5 x8) - x3 x8 (x6 x8) / (8 : ℝ) ≤ (↑(x4 x8 (x5 x8)) : ℝ) := by
  obtain ⟨N₀, hN₀, hN⟩ := FareyAssemble.sift_cut3_of_uniform_budget hP2
  refine ⟨N₀, hN₀, ?_⟩
  intro n hn _ he
  first
    | exact hN n hn he
    | simpa only [FareyBrun.cut, FareyBrun.mainTerm, FareyBrun.scale, FareyBrun.good,
        FareyBrun.primes, FareyBrun.window, FareyBrun.sift, Nat.cast_ofNat] using hN n hn he
    | convert hN n hn he using 2 <;> norm_num

end FareyTask
