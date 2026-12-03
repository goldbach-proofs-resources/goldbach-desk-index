import Mathlib
import Conjectures.Goldbach.FareyCubeSqrtDensityRatio

/-!
# G2-c / G2-b′ (step 1) — 区间乘积的指数形式与线性化误差（显式常数 8）

本文件是级比形式 `∏_{z₀<p≤z}(1−2/p) = (log z₀/log z)²(1 + O(1/log z₀))` 的**局部零件**：

* `log_prod_one_sub_two_div`：乘积取对数（每个因子为正，`p ≥ 3`）；
* `sum_abs_log_error_le`：`|Σ(log(1−2/p) + 2/p)| ≤ 8·Σ1/p²`（常数 8 显式）；
* `prod_two_le_exp` / `exp_le_prod_two`：由上面两条得到
  `exp(−2Σ1/p − 8Σ1/p²) ≤ ∏(1−2/p) ≤ exp(−2Σ1/p + 8Σ1/p²)`。

**接口约定**（给 f2 的 `hitLeft`）：递推每段的权重只用级比
`(log z₀/log z)²(1 ± c/log z₀)`，`2 ≤ z₀ ≤ z`；
**起点 `z₀ = 1` 时 `log z₀ = 0`，级比退化，必须单独处理**（`cut n 4096 = 1` 那一段）。

下游待接（下一块）：`Σ_{z₀<p≤z}1/p = log(log z/log z₀) + (E₂ z − E₂ z₀)`，
`|E₂| ≤ C/log`（`FareyCubeSqrtDensityRatio.mertensSecond` 的 ∃C），
再用 `Σ1/p²` 的尾部界 `≤ 1/z₀` 把 `8Σ1/p²` 压成 `O(1/log z₀)` 量级。
-/

open Finset

namespace BuchG2c

/-- `p ≥ 3` 时因子为正。 -/
theorem one_sub_two_div_pos {p : ℕ} (hp : 3 ≤ p) : (0 : ℝ) < 1 - 2 / (p : ℝ) := by
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hpos : (0 : ℝ) < (p : ℝ) := by linarith
  rw [sub_pos, div_lt_one hpos]
  linarith

/-- 乘积取对数。 -/
theorem log_prod_one_sub_two_div (S : Finset ℕ) (h3 : ∀ p ∈ S, 3 ≤ p) :
    Real.log (∏ p ∈ S, (1 - 2 / (p : ℝ))) = ∑ p ∈ S, Real.log (1 - 2 / (p : ℝ)) := by
  rw [Real.log_prod]
  exact fun p hp => (one_sub_two_div_pos (h3 p hp)).ne'

/-- 线性化误差（显式常数 8）：`|Σ(log(1−2/p) + 2/p)| ≤ 8·Σ 1/p²`。 -/
theorem sum_abs_log_error_le (S : Finset ℕ) (h4 : ∀ p ∈ S, 4 ≤ p) :
    |∑ p ∈ S, (Real.log (1 - 2 / (p : ℝ)) + 2 / (p : ℝ))|
      ≤ 8 * ∑ p ∈ S, (1 / (p : ℝ) ^ 2) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ p ∈ S, |Real.log (1 - 2 / (p : ℝ)) + 2 / (p : ℝ)|
      ≤ 8 * (1 / (p : ℝ) ^ 2) := by
    intro p hp
    have hp4 : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h4 p hp
    have hpos : (0 : ℝ) < (p : ℝ) := by linarith
    have ht : 2 / (p : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hpos]
      linarith
    have h0 : (0 : ℝ) < 2 / (p : ℝ) := by positivity
    have hb := ErdosStraus.PrimeEstimates.Mertens.abs_log_one_sub_add_le h0 ht
    have heq : 8 * (1 / (p : ℝ) ^ 2) = 2 * (2 / (p : ℝ)) ^ 2 := by
      field_simp
      ring
    rw [heq]
    exact hb
  calc ∑ p ∈ S, |Real.log (1 - 2 / (p : ℝ)) + 2 / (p : ℝ)|
      ≤ ∑ p ∈ S, 8 * (1 / (p : ℝ) ^ 2) := sum_le_sum hterm
    _ = 8 * ∑ p ∈ S, (1 / (p : ℝ) ^ 2) := (Finset.mul_sum _ _ _).symm

/-- 上界：`∏(1−2/p) ≤ exp(−2Σ1/p + 8Σ1/p²)`。 -/
theorem prod_two_le_exp (S : Finset ℕ) (h4 : ∀ p ∈ S, 4 ≤ p) :
    (∏ p ∈ S, (1 - 2 / (p : ℝ)))
      ≤ Real.exp (-2 * ∑ p ∈ S, (1 / (p : ℝ)) + 8 * ∑ p ∈ S, (1 / (p : ℝ) ^ 2)) := by
  have h3 : ∀ p ∈ S, 3 ≤ p := fun p hp => le_trans (by norm_num) (h4 p hp)
  have hpos : 0 < ∏ p ∈ S, (1 - 2 / (p : ℝ)) :=
    prod_pos (fun p hp => one_sub_two_div_pos (h3 p hp))
  have hlog := log_prod_one_sub_two_div S h3
  have hsplit : ∑ p ∈ S, Real.log (1 - 2 / (p : ℝ))
      = -(2 * ∑ p ∈ S, (1 / (p : ℝ)))
        + ∑ p ∈ S, (Real.log (1 - 2 / (p : ℝ)) + 2 / (p : ℝ)) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    ring_nf
  have hberr := sum_abs_log_error_le S h4
  have hupper : ∑ p ∈ S, Real.log (1 - 2 / (p : ℝ))
      ≤ -2 * ∑ p ∈ S, (1 / (p : ℝ)) + 8 * ∑ p ∈ S, (1 / (p : ℝ) ^ 2) := by
    rw [hsplit]
    linarith [(abs_le.mp hberr).2]
  calc (∏ p ∈ S, (1 - 2 / (p : ℝ))) = Real.exp (Real.log (∏ p ∈ S, (1 - 2 / (p : ℝ)))) :=
        (Real.exp_log hpos).symm
    _ = Real.exp (∑ p ∈ S, Real.log (1 - 2 / (p : ℝ))) := by rw [hlog]
    _ ≤ Real.exp (-2 * ∑ p ∈ S, (1 / (p : ℝ)) + 8 * ∑ p ∈ S, (1 / (p : ℝ) ^ 2)) :=
        Real.exp_le_exp.mpr hupper

/-- 下界：`exp(−2Σ1/p − 8Σ1/p²) ≤ ∏(1−2/p)`。 -/
theorem exp_le_prod_two (S : Finset ℕ) (h4 : ∀ p ∈ S, 4 ≤ p) :
    Real.exp (-2 * ∑ p ∈ S, (1 / (p : ℝ)) - 8 * ∑ p ∈ S, (1 / (p : ℝ) ^ 2))
      ≤ ∏ p ∈ S, (1 - 2 / (p : ℝ)) := by
  have h3 : ∀ p ∈ S, 3 ≤ p := fun p hp => le_trans (by norm_num) (h4 p hp)
  have hpos : 0 < ∏ p ∈ S, (1 - 2 / (p : ℝ)) :=
    prod_pos (fun p hp => one_sub_two_div_pos (h3 p hp))
  have hlog := log_prod_one_sub_two_div S h3
  have hsplit : ∑ p ∈ S, Real.log (1 - 2 / (p : ℝ))
      = -(2 * ∑ p ∈ S, (1 / (p : ℝ)))
        + ∑ p ∈ S, (Real.log (1 - 2 / (p : ℝ)) + 2 / (p : ℝ)) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    ring_nf
  have hberr := sum_abs_log_error_le S h4
  have hlower : -2 * ∑ p ∈ S, (1 / (p : ℝ)) - 8 * ∑ p ∈ S, (1 / (p : ℝ) ^ 2)
      ≤ ∑ p ∈ S, Real.log (1 - 2 / (p : ℝ)) := by
    rw [hsplit]
    linarith [(abs_le.mp hberr).1]
  calc Real.exp (-2 * ∑ p ∈ S, (1 / (p : ℝ)) - 8 * ∑ p ∈ S, (1 / (p : ℝ) ^ 2))
      ≤ Real.exp (∑ p ∈ S, Real.log (1 - 2 / (p : ℝ))) := Real.exp_le_exp.mpr hlower
    _ = Real.exp (Real.log (∏ p ∈ S, (1 - 2 / (p : ℝ)))) := by rw [hlog]
    _ = ∏ p ∈ S, (1 - 2 / (p : ℝ)) := Real.exp_log hpos

end BuchG2c
