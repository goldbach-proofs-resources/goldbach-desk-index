import Mathlib
import Conjectures.Goldbach.FareyCubeSqrtDensityRatio
import Conjectures.Goldbach.FareyInitialSieveLower

/-!
# G1 — Farey 深筛的常数基底（`vol ↔ mainTerm` 对接 + 显式 `4/9` 比值）

本文件把两套已验证的机器对接起来，交付 F-1 族（`17/18 = 1 − (4/9)/8`）所需的常数基底：

* `primesUpTo_eq` / `factors_eq` / `vol_eq_mainTerm`：`Conjectures.Goldbach.FareyCubeSqrtDensityRatio`
  里的体积 `GoldbachLateDensity.vol` 与 `Conjectures.Goldbach.FareyInitialSieveLower` 里的
  `FareyBrun.mainTerm` 是同一个函数；
* `cut_eq_floor_low`：`FareyBrun.cut n 3 = ⌊low n⌋₊`；
* `ratio_eq_tail`：`mainTerm n √n / mainTerm n (cut n 3) = tail n`；
* `tail_explicit_upper`：`tail n ≤ (4/9)·exp(误差项)`，误差项显式且 → 0；
* `sqrt_term_budget`：由此得 `mainTerm n √n / 8 ≤ (1/18)·E n·mainTerm n (cut n 3)`，
  其中 `E n = exp(2(log(3/2) − mass(good n)) + (8/low n)·mass(good n)) → 1`，
  即 F-1 族需要的 `17/18` 常数基底（带显式余量）。
-/

open Finset

namespace BuchG1

/-- `ErdosStraus.PrimeEstimates.Mertens.primesUpTo` 与 `FareyBrun.primes` 是同一个集合。 -/
theorem primesUpTo_eq (z : ℕ) :
    ErdosStraus.PrimeEstimates.Mertens.primesUpTo z = FareyBrun.primes z := by
  ext p
  rw [ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo]
  simp only [FareyBrun.primes, mem_filter, mem_Icc]
  constructor
  · rintro ⟨hp, hz⟩
    exact ⟨⟨hp.two_le, hz⟩, hp⟩
  · rintro ⟨⟨h2, hz⟩, hp⟩
    exact ⟨hp, hz⟩

/-- 两边的筛素数集合（去掉整除 n 的）相同。 -/
theorem factors_eq (n z : ℕ) :
    GoldbachLateDensity.factors n z = FareyBrun.good n z := by
  simp only [GoldbachLateDensity.factors, FareyBrun.good, primesUpTo_eq]

/-- 两套体积定义逐字同式。 -/
theorem vol_eq_mainTerm (n z : ℕ) :
    GoldbachLateDensity.vol n z = FareyBrun.mainTerm n z := by
  simp only [GoldbachLateDensity.vol, FareyBrun.mainTerm, FareyBrun.scale,
    FareyBrun.window, factors_eq]

/-- `FareyBrun.cut n 3` 就是 `⌊n^(1/3)⌋`（`low` 的取整）。 -/
theorem cut_eq_floor_low (n : ℕ) :
    FareyBrun.cut n 3 = ⌊GoldbachLateDensity.low n⌋₊ := by
  simp only [FareyBrun.cut, GoldbachLateDensity.low]
  norm_num

/-- `mainTerm n √n = tail n · mainTerm n (cut n 3)`：两个筛级的体积比就是 `tail`。 -/
theorem sqrt_mul_ratio (n : ℕ) (hn : 64 ≤ n) (he : Even n) :
    FareyBrun.mainTerm n n.sqrt
      = GoldbachLateDensity.tail n * FareyBrun.mainTerm n (FareyBrun.cut n 3) := by
  have hvr := GoldbachLateDensity.volume_ratio n hn he
  have hp1 : 0 < GoldbachLateDensity.vol n ⌊GoldbachLateDensity.low n⌋₊ :=
    GoldbachLateDensity.vol_pos n _ hn he
  have hp2 : 0 < GoldbachLateDensity.vol n n.sqrt :=
    GoldbachLateDensity.vol_pos n _ hn he
  have htail : 0 < GoldbachLateDensity.tail n := GoldbachLateDensity.tail_pos n hn
  have hmul : GoldbachLateDensity.vol n ⌊GoldbachLateDensity.low n⌋₊
      * GoldbachLateDensity.tail n = GoldbachLateDensity.vol n n.sqrt := by
    field_simp at hvr
    linarith [hvr]
  rw [cut_eq_floor_low, ← vol_eq_mainTerm, ← vol_eq_mainTerm]
  linarith [hmul]

/-- 显式 `4/9` 上界：`tail` 与 `4/9` 的偏差由一个显式、趋于零的指数控制。 -/
theorem tail_explicit_upper (n : ℕ) (hn : 64 ≤ n) :
    GoldbachLateDensity.tail n ≤ (4 / 9) * Real.exp
      (2 * (Real.log (3 / 2) - GoldbachLateDensity.mass (GoldbachLateDensity.good n))
        + (8 / GoldbachLateDensity.low n) * GoldbachLateDensity.mass (GoldbachLateDensity.good n)) := by
  set m : ℝ := GoldbachLateDensity.mass (GoldbachLateDensity.good n) with hm
  set c : ℝ := 8 / GoldbachLateDensity.low n with hc
  have hpos : 0 < GoldbachLateDensity.tail n := GoldbachLateDensity.tail_pos n hn
  have hbound : Real.log (GoldbachLateDensity.tail n) + 2 * m ≤ c * m :=
    (abs_le.mp (GoldbachLateDensity.log_tail_error n hn)).2
  have hlog : Real.log (GoldbachLateDensity.tail n) ≤ 2 * (Real.log (3 / 2) - m) + c * m
    - 2 * Real.log (3 / 2) := by linarith
  calc GoldbachLateDensity.tail n
      = Real.exp (Real.log (GoldbachLateDensity.tail n)) := (Real.exp_log hpos).symm
    _ ≤ Real.exp (2 * (Real.log (3 / 2) - m) + c * m - 2 * Real.log (3 / 2)) :=
        Real.exp_le_exp.mpr hlog
    _ = Real.exp (2 * (Real.log (3 / 2) - m) + c * m) / Real.exp (2 * Real.log (3 / 2)) := by
        rw [Real.exp_sub]
    _ = Real.exp (2 * (Real.log (3 / 2) - m) + c * m) / (9 / 4) := by
        congr 1
        rw [show (2 : ℝ) * Real.log (3 / 2) = (2 : ℕ) * Real.log (3 / 2) by push_cast; ring]
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)]
        norm_num
    _ = (4 / 9) * Real.exp (2 * (Real.log (3 / 2) - m) + c * m) := by
        field_simp
    _ = (4 / 9) * Real.exp
          (2 * (Real.log (3 / 2) - GoldbachLateDensity.mass (GoldbachLateDensity.good n))
            + (8 / GoldbachLateDensity.low n) * GoldbachLateDensity.mass
                (GoldbachLateDensity.good n)) := by
        rw [hm, hc]

/-- F-1 族的常数基底：右端项 `mainTerm √n / 8` 被 `(1/18)·E n·mainTerm (cut n 3)` 控制。 -/
theorem sqrt_term_budget (n : ℕ) (hn : 64 ≤ n) (he : Even n) :
    FareyBrun.mainTerm n n.sqrt / 8 ≤ (1 / 18) * Real.exp
      (2 * (Real.log (3 / 2) - GoldbachLateDensity.mass (GoldbachLateDensity.good n))
        + (8 / GoldbachLateDensity.low n) * GoldbachLateDensity.mass (GoldbachLateDensity.good n))
      * FareyBrun.mainTerm n (FareyBrun.cut n 3) := by
  have hratio := sqrt_mul_ratio n hn he
  have hbound := tail_explicit_upper n hn
  have hmain : 0 ≤ FareyBrun.mainTerm n (FareyBrun.cut n 3) := by
    rw [← vol_eq_mainTerm]
    exact (GoldbachLateDensity.vol_pos n _ hn he).le
  rw [hratio]
  nlinarith [hbound, hmain]

end BuchG1
