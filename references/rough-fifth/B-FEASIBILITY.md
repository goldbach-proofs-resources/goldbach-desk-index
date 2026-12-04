# B-FEASIBILITY — `Taske724d7d203de1af512de02c5` 的 box 接口能否承载半素数权重？

日期 2026-12-04 10:45Z · 专家 rough · 方法：源码逐行阅读 + 用**源码里的精确定义**做数值实验（无编译）

## 0. 二选一答案（先给结论）

| 问题 | 答案 |
|---|---|
| **接口能否承载半素数权重**（同一 A 集换权重，而不是换筛） | **能，且是设计本意**：`BoundingSieve.weights : ℕ → ℝ` 是 Mathlib 字段，`siftedSum` 就是「weights 在筛后 support 上的和」；上界 Rosser 定理对**任意权重**成立。`reflectedSieve` 就是"同一 A 集、任意非负权重"的构造子。 |
| **改一个 `tripleWeight → pairWeight`（Ω=3）就能收口任务吗** | **不能。差 1.4–4 倍。** 用源码里的 box 几何实测：半素数（Ω=2）层质量常数 **0.290**，三素数（Ω=3）层 **0.0050**（比值 **58×**，与候选集真实比 `C₃/C₄ = 0.146/0.003 ≈ 49` 交叉吻合）。而该装配能容忍的质量上界 = `θ·log(29/20)`：θ=1/20 时 0.0186（Ω=4 正是照这个**拟合**出 9/500=0.018，余量仅 **3%**）；θ=3/10 时 0.1115；θ=19/100 时 0.0706。 ⇒ 一层 switch 只能给出 **`C₃ ≤ 0.78·|C|`**（把下界筛振幅 s 顶到 5 也只到 ~0.21–0.26，仍差 1.4×）。**缺的正好是「第二层筛」，即真正的二维上界筛。** |
| 因此 2k 行估算 | **不可信**。2k 行只能复刻出 0.78（无用界）；到 0.3 需二维（5–8k 行，2–3 天）；到 0.19 超出该方法可达范围。 |

## 1. 接口事实（源码行号）

| 事实 | 位置 |
|---|---|
| `structure BoundingSieve`：字段 `support : Finset ℕ`、`prodPrimes`、**`weights : ℕ → ℝ`**、`weights_nonneg`、`totalMass`、`nu`（乘性、0<nu p<1） | `lean/.lake/packages/mathlib/Mathlib/NumberTheory/SelbergSieve.lean:53–73` |
| `multSum d = Σ_{n∈support, d∣n} weights n`；`rem d = multSum d − nu d·totalMass` | 同上 `:160`、`:165` |
| **`siftedSum = Σ_{d∈support, Coprime prodPrimes d} weights d`** | 同上 `:171`（`siftedSum_eq_sum_support_mul_ite :183`） |
| `mainSum muPlus = Σ_{d∣P} muPlus d·nu d`；`errSum = Σ |muPlus d|·|rem d|` | 同上 `:174`、`:177` |
| **任意权重**的上界：`siftedSum_le_mainSum_errSum_of_upperMoebius` | 同上 `:216` |
| 更锐的上界 Rosser 版本（项目 vended）：`siftedSum_le_mainSum_add_upperErrSum_upperRosser` | `Conjectures/Goldbach/RoughFifthMass.lean:8461` |
| 通用构造子：`reflectedSieve (N X : ℕ) (he : Even N) (w : ℕ → ℝ) (hw : ∀n, 0≤w n)` → `BoundingSieve`（support=A 集反射、prodPrimes=primorial、weights=w） | `Conjectures/Cuts/Task8d07a28158…lean:395`（**private，需复制 ~40 行**） |
| 两层权重：`boxSeq α M L U = convSeq α (primeInd L U) M U`，即 `n ↦ Σ_{m·k=n} α m·1_{k 素, k∈[L,U]}` | 同上 `:480`；`convSeq` 见 `Taske724…lean:65`；`primeInd` 见 `:90` |
| 半素数 switch **已经存在**：`TSw_alpha`（m=p₂p₃, p₂>N^{1/3}, p₂≤p₃, 窗口约束）、`TSw_beta`（[TSw_L,TSw_U] 素数指示）、`TSw_sieve : BoundingSieve`、`HasDimensionOneLocalProductBound (TSw_sieve x j) K` | `Taske724…lean:13577 / 13581 / 13744 / 13777` |
| box 几何（可直接复用，不改）：`TSw_delta = log^{-20}`、`TSw_L`、`TSw_J`、`TSw_U = min(L_{j+1}−1, N^{1/3})`、`TSw_M = ⌊N/U⌋`、`primorial` 只含 `q^5 ≤ N` 的素数 | `:13559–13571`；`RoughFifthMass.lean:44260` |
| 装配常数：`upperConstant = A/(49/20)·(9/500)`，`massBound : Σ_j boxMass_j ≤ (9/500)·(N/3/log N)`，`fromSwitched` 内 `hgap : 20·upperConstant < f`，`f = A·log(29/20)/(49/20)` | `Task8d07a28158…lean:978 / 1547 / 1631`；`f` 见 `:285` 的 `densityFactor` |

**关键点（回答 lead 的补充判据）**：`siftedSum` 的权重是**任意函数**，而且 `boxSeq = α ⊛ primeInd` 的**特征和会因式分解**：
`Σ_n boxSeq(α) n·χ(n) = (Σ_m α m·χ(m))·(Σ_k primeInd k·χ(k))`。
所以「同一 A 集换权重」确实支持，且 BV/特征和估计（`boxRemBound`，`:485`）对任意 α 成立——**接口不是瓶颈**。

## 2. 为什么一层 switch 不够（量化，这是本轮最有用的结论）

装配代数（从 `fromSwitched` 逐行读出，并用 Ω=4 的既有证明**验证**）：

```
目标 C_k ≤ θ·|hits|：
  需要  upperConstant < θ·f,   upperConstant = massConst·A/s,   f = A·log(s−1)/s,  s = 49/20
  ⇔     massConst < θ·log(s−1) = θ·0.3716            (A 完全约掉)
```
验证：Ω=4 用 `massConst = 9/500 = 0.018`，需要 `0.018 < (1/20)·0.3716 = 0.01858` —— **余量 3.2%**，说明 9/500 是照这个预算拟合出来的（不是自然常数）。

用源码里的精确定义（`TSw_*`、`boxLower`、`boundingSieve`）实测质量常数 `Σ_j boxMass_j / (N/3/log N)`：

| 权重层 | N=10^5 | N=10^6 | N=10^7 | 与探测值 |
|---|---|---|---|---|
| 三素数（Ω=4 用的，`tripleWeight`） | 0.00518 | 0.00601 | 0.00462 | 证明取 0.018（松弛 3.6×，合理） |
| **半素数（Ω=3 需要的，`pairWeight`）** | **0.2877** | **0.2968** | **0.2918** | **0.29** |
| 比值 | 55 | 49 | 63 | **≈58** |

交叉校验：候选集真实比值 `C₃/C₄ = 0.146/0.003 ≈ 49`，与质量比 58 同量级 ⇒ 实验可信。

代入预算：

| 目标 | θ | 预算 `θ·0.3716` | 半素数质量 0.29 | 结论 |
|---|---|---|---|---|
| Ω=4（已证） | 1/20 | 0.0186 | （三素数 0.005） | ✓ 通过（3% 余量） |
| `5669129`/`f5b7b74`/`4932edd`（3/10−ε） | 0.300 | **0.1115** | 0.29 | ✗ 差 **2.6×** |
| `3646dad1`（19/100） | 0.190 | **0.0706** | 0.29 | ✗ 差 **4.1×** |

把所有可调自由度榨干也不够：把下界筛振幅 s 从 2.45 顶到 s≈5（`log(s−1)` 从 0.372 涨到 1.386，是 `log(s−1)/s` 的最优区附近），
`ratio = massConst/log(s−1) = 0.29/1.386 = 0.21`，对 θ=0.3 仍差 **1.4×**，对 θ=0.19 差 **2.9×**；而 s 再大受 Suzuki 源契约范围与 `A/s` 上界常数限制，且 `boxMass` 的证明松弛不可能低于 1×。
⇒ **结论：一层 switch 的极限是 `C₃ ≲ 0.21·|C|`，落在 0.19 与 0.30 之间。这正是「二维上界筛」要补的那一层。**

## 3. 二维版最小可行设计（若 lead 决定投入）

把第二层也做成 box 和（嵌套）：对 m = b·c 再用 `boxSeq` 展开 b，
`count ≤ Σ_{j₁} Σ_{j₂} (boxMass^{(2)}_{j₁,j₂}) · (A/s + ε) · sieveDensity`，其中 `boxMass^{(2)}` 是**两层**质量。
所需新引理（≤8 条，按依赖排序）：

1. `pairWeight`（Ω=3 层）+ `pairWeight_nonneg`/`_le_one`（复制 `tripleWeight`，~40 行）
2. `boxSeq₂ = convSeq (pairWeight) (primeInd …)` 与 `boxWeight_nonneg`（复制，~20 行）
3. `reflectedSieve` 复制（private，~40 行）
4. `boxRemBound` 对 `pairWeight`（特征和因式分解，~30 行）
5. **`boxDistribution₂`**：对 `pairWeight` 的 BV 输入——**唯一真正的解析工作**（把 `roughFifthBVSubHalf` 应用到二层卷积；`RoughFifthMass.lean:43576`）
6. **`massBound₂`**：二层 chamber 坐标计数（`chamberStart/chamberEnd/chamberShift`、`quartetWeight` 的二层版本），**工作量最大**（估 1.5–2.5k 行）
7. `allBoxesUpper₂`（复制改常数，~120 行）
8. `fromSwitched`（复制改 θ，~150 行）

**规模/时间**：5 个复制件（≈400 行）+ `boxDistribution₂`（≈800 行）+ `massBound₂`（≈1.5–2.5k 行）+ 装配（≈300 行）⇒ **5–8k 行，单人 2–3 天**（含编译，2 MB 模块级别每次 30–90 min）。

## 4. 复用点清单（可直接 import，无需重写）

| 复用件 | 模块（白名单内） | 行号 |
|---|---|---|
| Selberg 上界筛全套 API | Mathlib `Mathlib.NumberTheory.SelbergSieve` | 53–260 |
| 上界 Rosser 定理 | `Conjectures.Goldbach.RoughFifthMass` | 8461 |
| 下界筛（`centralLower` 的分母） | `Conjectures.Goldbach.RoughFifthMass`（`RoughFifthMass` 主定理 + `sieveDensity_invlog_lower`） | 44263+、44438 |
| BV 定理（半素数与素数两层） | `Taske724d7d203de1af512de02c5`：`roughFifthBVSubHalf` / `conv_bv` | `RoughFifthMass.lean:43576` |
| box 几何 + 半素数 α/β + `TSw_sieve` + 局部积界 | `Taske724…` | 13559–14320 |
| 平方自由误差（`Cnsf` 那一项） | `Conjectures.Goldbach.RoughFifthSquareError` | 全文件 |
| 4-factor 装配模板 | `Conjectures.Cuts.Task8d07a28158…`（**private，复制不 import**） | 395–1673 |

## 5. 给 lead 的建议

1. **不要按「2k 行」立项**：2k 行只能得到 `C₃ ≤ 0.78|C|`，对三条 `3/10−ε` 任务（~7.3k 分）无用。
2. 若要做，按**二维 5–8k 行 / 2–3 天**立项，且明确验收点：先做 §3 的 1–4 号（≈500 行，1 天内可编过），再赌 5–6 号；`massBound₂` 是唯一可能翻车的环节（它的松弛必须 < 1.4×，而 Ω=4 当时的松弛是 3.6× ⇒ 需要比当年更紧的计数，这是**真实风险**）。
3. **更便宜的备选**：把 s 顶到 ≈4–5 的一层版（约 +300 行改动）能到 `C₃ ≲ 0.21–0.26·|C|`，仍不够 0.3，但足够证 **更弱的**陈述；不过本家族没有 0.25 一档的任务，所以没有分数价值。
4. 结论与 `TRIAGE.md §5` 一致：`0.19` 那条（`3646dad1`）在**任何**一层/两层 box 方案下都不划算；`3/10−ε` 三条才是二维筛的合理目标。
