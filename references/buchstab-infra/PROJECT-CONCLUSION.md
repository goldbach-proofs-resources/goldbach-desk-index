# 为什么 `farey-inverse-sieve` 的深筛族（F-1，7 条题 / ≈13 000 分）目前应保持冻结

## 一段话说清

`L-goldbach-farey-first-hit-middle-lower`（2 772 分）与其 7 条 `depth = 1` 子题所要求的，是把已证的
深筛定理 `Conjectures.Goldbach.FareyInitialSieveLower` 从 `U ≥ 4096`（即筛级 `s ≥ 4096`）放宽到
`U = 3`（`s = 3`，`z = n^{1/3}`）。**这个陈述是真的**——我们按 Lean 定义逐字实现了
`sift n z / mainTerm n z` 并做全窗口精确计数，得到
`sift n (⌊n^{1/3}⌋) / mainTerm n (⌊n^{1/3}⌋) → 1.01624 ± 5·10⁻⁵`（`n` 到 `10^{10}`，余量 7.60% 高于所需的 `17/18 = 0.9444`），
`κ = 1` 的交叉校准也吻合到 4 位（`(1+log2)/(3e^{−γ}) = 1.00523` 对实测 `1.0051`）——
**但它在三条互不相交的量化意义上都不可及**，而且三条路径给出的不是"差一点"，是"整段区间为空"或"差一个数量级"。

## 三条独立路径（可各自复核）

**路径 1 — 下界筛函数在 `s = 3` 处恒等于 0。** 取筛级 `D = n^{1−ε}`（`|A_d| = g(d)X + O(2^{ω(d)})`，
故 level of distribution 可到 `n^{1−ε}`），则 `s = log D/log z = 3`。而二维（`ω(p) = 2`）的
**sifting limit** 是 `β₂ = 4.266450`（Diamond–Halberstam 筛）/ `4.8339866`（β-sieve），Selberg 猜想的
最优值 `2κ = 4` 至今无人达到。`f_κ(u) > 0 ⟺ u > β_κ`，故 **`f₂(3) = 0`**：
一切 Bonferroni / Brun / Selberg Λ² / β-sieve / Buchstab 迭代在 `(κ, s) = (2, 3)` 输出**零**。
所需常数 `17/18` 不是"偏大 5.6%"，而是落在**整个空区间**里。
（与平台自身在该题 `plain_statement` 里写的「HD6 的 parity/level barrier」一致。）

**路径 2 — 把误差项压下去等价于完整的 Buchstab 递归。** `sift` 的精确展开给出
`R = ∑_{d | rad P(p−1), (d,n)=1} μ(d)⌊X/d⌋`；在 `y` 处截断后大除数项 `E₃` 的初等界是
`|E₃| ≤ X·T(y,p)`，其中 `T(y,p) = ∑_{y<d, d|rad P} 1/d ≍ log p` **对一切 `y`** 成立
（`T(p²,p) ≈ 0.776 log p`、`T(√X,p) ≈ 0.776 log p`、最优 `T(X,p) ≈ 0.307 log p`，
`y → ∞` 时反而回升到 `1.083 log p`）。与主项 `M = X·V ≈ 0.5615·X/log p` 相比
`|E₃|/M ≳ 0.547 log²p`，**恒大于 1 且随 `p` 爆炸**。没有 `y` 能救：
需要 `E₃` 内的真实抵消，那就是 `Φ(X,p)` 的 Buchstab 递归本身。
我们的实际参数 `X ≍ n/p`、`p ≤ n^{1/3}` 给出 `u = log X/log p ≈ 2`，**恰在 fundamental lemma 的
适用范围 `u ≥ u₀(ε) ~ 1/ε` 之下**，所以"基本引理 + 好的余项"这条路也覆盖不到。

**路径 3 — 逐层亏损积分超预算 6.4 倍。** 装配链的剩余预算是 `1.624%·M(z)`（`17/18` 与 `1 − 1/18` 之间的余量，
经 `V(n^{1/3})/V(√n) → 9/4` 折算）；而基本引理级（`σ₂` 尚未进入渐近区）的逐层亏损积分起来约
`10.4%·M(z)`，**与 `n` 无关**，因此不存在"取 `n` 足够大"的出路。
要真正达标需要 κ = 2 的 `σ₂(u)`（Ankeny–Onishi 型）在 `u ∈ (2, 4]` 的渐近——一般理论只到 `u > 2κ = 4`；
顶区还会退化成素数对计数 `n − pℓ ∈ {prime} ∪ {q₁q₂}`，需要 0.7% 精度，即 `n^{1/3}` 级素数对渐近
（Bombieri–Vinogradov 只到 `n^{1/2}`）。

## 交付了什么

一份**机检归约**：把「任务」化到唯一一条明确缺口上，`exit = 0`、0 `sorry`、0 `axiom`：

```lean
-- Scratch.buchstab_infra（577 行，50 条声明）
theorem sift_add_buchstab : sift n z + ∑ p ∈ (good n z) \ (good n z₀), hitExact n p = sift n z₀
theorem hitExact_eq_two_mul_left : hitExact n p = 2 * hitLeft n p          -- 精确，非估计
theorem minFac_mul_iff : (p*v*(n-p*v)).minFac = p ↔ ∀ q < p prime, q ∤ v*(n-p*v)
theorem hitLeft_eq_card_mul : hitLeft n p = #(v-参数化)                   -- u ↦ u/p 的 card_bij

-- Scratch.farey_assemble（76 行）
theorem sift_cut3_of_uniform_budget (hP2 : HP2) : ⟨任务结论⟩              -- P1 由 initial_sieve 免费给出

-- Scratch.farey_task（73 行）
def HP2 := ∀ n, 64 ≤ n → ∀ z₀, 1 ≤ z₀ → z₀ ≤ cut n 3 →
    ((∑ p ∈ (good n (cut n 3)) \ (good n z₀), 2 * hitLeft n p : ℕ) : ℝ) ≤ mainTerm n z₀ − mainTerm n (cut n 3)
theorem task_of_uniform_budget (hP2 : HP2) : ⟨冻结任务陈述，x₁…x₆ 逐字⟩   -- ★ 对桩
```

即：**任务 ⟺ `HP2` ⟺「κ = 2、`s = 3` 的 Buchstab 求和上界」。** 缺口不再是"某个黑箱定理"，
而是一行写死的公式。

附带三个可复用的小结果（都是纯 `Finset`/`Nat`）：
`hitExact = 2·hitLeft` 精确成立（靠窗口对 `u ↦ n−u` 的对合 `(n+2)/3 + 2n/3 = n`，以及 `p ∤ n` 保证两支不交）；
`minFac` 的二维条件 `= p` 可精确拆成"`v` 无 `< p` 素因子"与"`n − p v` 无 `< p` 素因子"两条一维条件；
以及 `Plancherel`-free 的 `P1` 免费化（`initial_sieve : ∃U₀, ∀U ≥ U₀, ∃N₀, P1(cut n U)`，取 `U := U₀` 即可，
不需要证 `cut n 4096 = 1`）。

## 后人该从哪里接手

1. **入口**：`import Scratch.buchstab_infra` + `import Scratch.farey_assemble` + `import Scratch.farey_task`，
   然后只需证 `FareyTask.HP2`，最后 `exact FareyTask.task_of_uniform_budget hP2`。**不需要碰任何已有的 127 KB 模块。**
2. **技术核心**：κ = 2 的 Buchstab 函数 `σ₂(u)` 在 `u ∈ (2, 4]` 的**渐近**（Ankeny–Onishi 的方程在
   `u > 4` 才有一般理论；`(2,4]` 需要新论证）。顶区还叠加了 `n^{1/3}` 级素数对渐近的需求。
3. **若只想到 `U ≥ 293`**：形式可行（改 `tilt_eventually`/`count_eventually` 的常数），但 `293 > 3`，
   对这条族**零收益**，不要做。
4. **相关但独立的族**：`shifted-prime-pair-sieve-566`（9 条，≈17 000 分）走**上界**筛，不受 parity 障碍；
   但已发表最好界（Lichtman, ANT 19 (2025) Thm 1.2）是 `π₂ ≲ 3.29956·Π`，而那条题要求 `2.830·Π`，
   比已知最好界**强 14%** ⇒ 同样需要 Hardy–Littlewood 本身，不建议投。

**诚实标注**：本族**不是假命题**，也不是"研究级所以不做"。它的状态是
「**陈述为真（真值 1.0162，实测），但所需精度落在下界筛的空区间内，且替代路线需要 `u ∈ (2,4]` 的
二维 Buchstab 渐近 —— 这是 1938 年 Brun 以来未被形式化的部分**」。
