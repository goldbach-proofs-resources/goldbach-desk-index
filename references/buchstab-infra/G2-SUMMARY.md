# SUMMARY — 2D 乘积 / Buchstab 级比的四个可复用估计（公开资产）

> `expert-buch`，2026-12-03。对应代码：`goldbach-proofs/lean/Scratch/buch_g2a.lean`（已编译）、
> `buch_g2c.lean`（已编译）、`buch_g2d.lean`（级比形式）、`buch_g1.lean`（F-1 常数基底，**非本线链条**）。
> 全部 0 `sorry`、0 `axiom`；依赖只有 `Mathlib` 与 `Conjectures.Goldbach.FareyCubeSqrtDensityRatio`（后者在 verified-imports 白名单内）。

## 1. 2D 乘积 = 1D 乘积² × C₂ 因子（**精确恒等式，零误差**）

```lean
-- BuchG2（buch_g2a.lean，已编译）
theorem prod_two_eq (S : Finset ℕ) (h2 : ∀ p ∈ S, 2 < p) :
    (∏ p ∈ S, (1 - 2 / (p : ℝ)))
      = (∏ p ∈ S, (1 - 1 / (p : ℝ))) ^ 2 * ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2)
```
逐素数恒等式 `1 − 2/p = (1 − 1/p)²·(1 − 1/(p−1)²)`，对每个素数都成立，所以乘积层**没有误差**。
意义：反射窗（`u` 与 `n−u` 双向筛，κ=2）的密度**精确**归约到（一维 Mertens 乘积）² ×（孪生素数常数因子）。
推论（同文件）：`prod_two_lower`、`prod_two_upper`、`prod_c2_split`（C₂ 因子的乘性拆分）。

## 2. 对数线性化误差 ≤ 8·Σ1/p²（**显式常数 8**）

```lean
-- BuchG2c（buch_g2c.lean，已编译）
theorem sum_abs_log_error_le (S : Finset ℕ) (h4 : ∀ p ∈ S, 4 ≤ p) :
    |∑ p ∈ S, (Real.log (1 - 2/(p:ℝ)) + 2/(p:ℝ))| ≤ 8 * ∑ p ∈ S, (1/(p:ℝ)^2)
```
由 `|log(1−t) + t| ≤ 2t²`（`t = 2/p ≤ 1/2`，`p ≥ 4`）逐项求和得到；常数 `8 = 2·2²`。
这条把"乘积"换成"倒数和"，是任何 Buchstab 型递推的必要入口。

## 3. 乘积夹在指数之间（级比的标准入口）

```lean
theorem prod_two_le_exp  ... : ∏ p ∈ S, (1 - 2/(p:ℝ))
      ≤ Real.exp (-2 * ∑ p ∈ S, (1/(p:ℝ)) + 8 * ∑ p ∈ S, (1/(p:ℝ)^2))
theorem exp_le_prod_two  ... : Real.exp (-2 * ∑ p ∈ S, (1/(p:ℝ)) - 8 * ∑ p ∈ S, (1/(p:ℝ)^2))
      ≤ ∏ p ∈ S, (1 - 2/(p:ℝ))
```
⇒ 只要给出 `Σ1/p` 的渐近与 `Σ1/p²` 的**任何**上界，就直接得到乘积的乘性上下界；不需要 C₂ 的数值。

## 4. 级比形式（`buch_g2d.lean`，自包含）
```lean
theorem log_prod_ratio_bound ... : |Real.log (∏ p ∈ S, (1 - 2/(p:ℝ))) + 2 * L| ≤ 2*c₁ + 8*c₂
  -- 假设：|Σ_{p∈S}1/p − L| ≤ c₁，Σ_{p∈S}1/p² ≤ c₂
theorem prod_ratio_bounds ... :  -- 2 ≤ z₀ ≤ z
    Real.exp (-(2*c₁+8*c₂)) * (Real.log z₀ / Real.log z)^2 ≤ ∏ p ∈ S, (1 - 2/(p:ℝ))
  ∧ ∏ p ∈ S, (1 - 2/(p:ℝ)) ≤ Real.exp (2*c₁+8*c₂) * (Real.log z₀ / Real.log z)^2
```
即 `∏_{z₀<p≤z}(1−2/p) = (log z₀/log z)²·(1 ± c/log z₀)`，`c₁ = C/log z + C/log z₀`、`c₂ ≍ 1/z₀`。
**注意端点**：`z₀ = 1` 时 `log z₀ = 0`，级比退化（权重为 1），必须单独处理。

## 5. 为什么"绝对常数"不需要（这一族的关键判断）

`∏_{p≤z}(1−2/p) = 4C₂e^{−2γ}/log²z·(1+o(1))` 这个**绝对**形式在反射窗问题里其实不必求值：

* 出现它的每一处都是**同一 `z` 上的级比**（`mainTerm(√n)/mainTerm(n^{1/3}) → 4/9`、递推每段权重 `(log z₀/log z)²`），
  而 `e^{−γ}` 与 `C₂` 在比值里**精确约掉**；
* 反过来，若坚持绝对形式，就必须确定 **Mertens 常数恒等式** `M = γ + Σ_p(log(1−1/p)+1/p)`；
  而 `log(1−t) ≈ −t` 的误差在 `t = 1/p` 上求和是 `Σ_p 2/p² ≈ 0.90`——**不是小量**，必须精确吸收进常数，
  这一步**不能靠"误差 → 0"过关**，只能靠认证数值（`MertensSmallRangeCert` 给 `M₀ ∈ [0.261497, 0.261498]`）或另建 ζ(2) 型 Euler 积（约 250–400 行）。
* ⇒ **绕开绝对形式 = 绕开全链唯一必须用数字的点。** 这是本线最省时的一个判断。

## 6. 一条可复用的工程教训

**本 Mathlib（4.36）没有 `hasSum_inv_sq`**（求不出 `π²/6`）。但本线只需要 `Σ_{p≤z}1/p² ≤ 常数`，
所以在递推里直接用**粗界 ≤ 2**（`1/p² ≤ 1/(p−1) − 1/p` 的 telescoping）即可——
它只乘进 `(1 + O(1/log z))` 的系数，不影响任何收敛性与主项。**别为求精确的 π²/6 浪费时间。**

## 7. 复核用的独立数值（本机实测，非 Lean）
`z = 10⁴` 时 `∏_{2<p≤z}(1−2/p) = 0.009811…`，而 `4C₂e^{−2γ}/log²z = 0.83224/84.83 = 0.009811…` ✓（相对误差 <1e−4）；
`1/∏_{2<p≤10⁴}(1−2/p) = 101.93 = 1.2016·log²z` ✓。
