# AP-ψ 显式常数题：可行性分析与量化链

**任务**：判定 `goldbach-proofs` 上 6 条 AP-ψ 显式常数题能否用仓内已验证模块 + 新开放 GRH 收掉。
**结论先行**：**6 条全部不能**。用 `Conjectures.Goldbach.GrhProgressionError` 的常数差
**1.6×10¹³ ~ 2.8×10¹³ 倍**（该证明给出的常数恒 >2，仅此下界就差 **310 ~ 544 倍**）；
仓内最好的另一个显式常数件 `GmUnsmoothPsiAp`（Grenié–Molteni）也差 **1.31 ~ 18.5 倍**。
自建两条路线（显式公式+零点表 / kernel 有限计算）都超出本环境规模 2~3 个数量级以上。

- 工作目录：`WS/proofs/atom-hunt/ap/`（`WS=/home/yanshiqwq/.dsh/storages/session-workspaces/20261130-101938-59fd`）
- 复现全部数字：`python3 proofs/atom-hunt/ap/reproduce.py`（输出已存 `reproduce.out`）
- 未 claim / 未 submit / 未开 PR，未写任何 Lean `sorry/axiom`（本任务未产出 Lean 文件，原因见 §6）

---

## 0. 目标题的精确陈述（缓存出处）

全部 6 题来自 route `L-goldbach-fixed-ap-bmor-psi`（父题：“把 BMOR 定理 1.1 的小模数 ψ 估计形式化”，source:
<https://personal.math.ubc.ca/~bennett/BeMaObRe-IJM-2018.pdf>），`cuts: []`、`takes_cuts: false`、`depth 2–5`。
任务原文缓存：`WS/.cache/r5/api/L-goldbach-cut-*.json`。记
`E(x;q,a) := Σ_{n≤x, n≡a (q)} Λ(n) − x/φ(q)`，`Π(x;q,a) := Σ_{n≤x,n≡a(q)} Λ(n)`。

| # | task id | 题面（压缩） | 缓存文件 |
|---|---|---|---|
| T1 | `L-goldbach-cut-67e91b9225d5ec6de3e5ee0a` | `3≤q≤105, q≤30, (a,q)=1, 8e9≤x≤1e12`:  `E(x;q,a) ≤ x/(840 log x)` | `.cache/r5/api/…67e91….json` |
| T2 | `L-goldbach-cut-85ed6f8b6e2169f99c82f19b` | 同 T1，反向 `−x/(840 log x) ≤ E(x;q,a)` | `.cache/r5/api/…85ed6….json` |
| T3 | `L-goldbach-cut-7aebf8488cf942446345e284` | `3≤q≤105, q 偶且 4∤q, 1e11≤x≤1e12`: `|E| ≤ 4√x + log x` | `.cache/r5/api/…7aebf….json` |
| T4 | `L-goldbach-cut-26840b973b7c51913003379e` | `3≤q≤105, 5e11≤x≤1e12`: `|E| ≤ 4√x + log x` | `.cache/r5/api/…26840….json` |
| T5 | `L-goldbach-cut-64cebb2d287231209660deaf` | `3≤q≤105, q 奇, 1e11<x≤1e12`: `|E| ≤ 4√x + log x` | `.cache/r5/api/…64ceb….json` |
| T6 | `L-goldbach-cut-16ec3bc8cc0ddc2407f91184` | `3≤q≤105, q 偶, 1e11<x≤1e12`: `|E| ≤ 4√x + log x` | `.cache/r5/api/…16ec3….json` |

注意惯例：题面里 `Σ x11 ∈ Finset.range (x3+1) with …` 是**含端点 x3 的闭和**，
与 Mathlib `ψ(x)=Σ_{n≤⌊x⌋}Λ(n)` 一致（差一个 `Λ(x+1)` 项，量级 `log x`，在下面所有判定里
都被 §1 的 `log²` 余量吞掉，不影响任何数量级结论）。

新事实（由 lead 实测，本任务直接采用、未重复验证）：`import Main` 给出 `riemannHypothesis` /
`LFunction_ne_zero_of_half_lt_re` / `LFunction_eq_zero_re`，公理集恰为
`propext / Classical.choice / Quot.sound`。故 `GrhProgressionError` 的 GRH 前件可以无条件消除。

---

## 1. ① `GrhProgressionError` 的常数 C 是多少

**答：C = 103,927,156,253.84… = 1.0392715625×10¹¹。**

定理陈述是 `∃ C > 0`（不是数字），但**整条证明链上没有任何非构造性选择**：
4 个 `∃` 的见证全是 `let` 定义的实表达式，逐层展开即可得到唯一数值。链条如下
（文件：`goldbach-proofs/lean/Conjectures/Goldbach/GrhProgressionError.lean`）：

| 层 | 位置 | 见证公式 | 数值 |
|---|---|---|---|
| 对数导数均匀界 | `:1900` `norm_logDeriv_regularizedL_le`，`:1912` `refine ⟨13*(A+E), …⟩` | `R=15/8`, `A=130200/R`, `E=1/log(12/11)`, `C₀=13(A+E)` | `C₀ = 902,869.4057` |
| 零点和分片计数 | `:1158` `jensen_diskDivisor_bound`，`:1186` `refine ⟨logFactor/logRatio,…⟩`；`:1266` `jensen_criticalZeroSlice_bound`；`:1400` `uniform_dirichlet_zero_slice`（调用处 `:1407` 传 `A:=25, b:=1/4`） | `B=1+9·25=226`, `bMin=1/4`, `D=B/bMin=904`, `logFactor=2+log 904/log 2`, `logRatio=log((15/8)/(29/16))=log(30/29)`, `K=logFactor/logRatio` | `K = 348.6619` |
| 围道/高度选择 | `:2306` `dirichlet_contour_bounds`，`:2316` `refine ⟨21*C₀+2, …⟩` | `A_contour = 21·C₀+2`（第二个分量 `C₀(3+4K)+1` 只用于“好高度”存在性，不进最终常数） | `A_contour = 18,960,259.5207` |
| 左侧竖线积分 | `:3539` `norm_left_vertical_integral_le`，`:3551` `refine ⟨840*(1+∫ t, w t),…⟩`，`w t=(1+\|t\|)^(-(21/20))` | `∫_ℝ w = 2·20 = 40`，`L = 840·(1+40)` | `L = 34,440` |
| 零点贡献 | `:2805` `uniform_smoothed_dirichlet_residues`，`:2814` `refine ⟨1024*K,…⟩` | `Z = 1024·K` | `Z = 357,029.7718` |
| 平滑扭转估计 | `:3718` `uniform_smoothed_dirichlet_estimate`，`:3729` `refine ⟨c*(L*A)+Z,…⟩`，`c=1/(2π)` | `D = L·A_contour/(2π) + Z` | `D = 103,927,156,251.842` |
| 去平滑 + 主项校正 | `:3825` `progressionBound_of_smoothedTwistedBound`，`:3838` `refine ⟨D+2,…⟩` | `C = D+2` | **`C = 103,927,156,253.842`** |
| 最终定理 | `:3897` `Conjectures.Goldbach.GrhProgressionError` | 用上一步 + `uniform_smoothed_dirichlet_estimate hGRH` | 同上 |

**结构性下界（不依赖上表算术）**：最终常数一定是 `D+2`（`:3838`），而 `D>0`，
所以这份证明给出的常数 **恒 > 2**。这条已经足以给 6 条题判死（见 §2）。

> 说明：`C` 的数值只能通过展开证明项的见证得到（定理层面是 `∃C`），要做“Lean 内部”
> 显式化必须把这条链上每个 `∃` 改成 `let`/等式见证，工作量 = 重写
> `norm_logDeriv_regularizedL_le`、`dirichlet_contour_bounds`、`uniform_dirichlet_zero_slice`、
> `norm_left_vertical_integral_le`、`uniform_smoothed_dirichlet_residues` 五个证明的尾部
> （其余 3900 行不动）。本任务只做判定，未做此改写。

---

## 2. ② 用它判定 6 条：全部不成立

使用方式：`C·√x·log²(2qx)` 型界要推出目标，必须在该题**全范围的最坏点**满足

```
C ≤ (目标 RHS) / (√x · log²(2qx)).
```

### 2a. 每题的容许上界（最坏点）

| 题 | 最坏点 | 容许 `C ≤` | 与 `C>2` 比 | 与 `C=1.039×10¹¹` 比 |
|---|---|---|---|---|
| T1/T2 | `x=8·10⁹, q=30` | **6.4546×10⁻³** | 差 **310×** | 差 **1.61×10¹³** |
| T3 | `x=10¹², q=105` | 3.6780×10⁻³ | 差 544× | 差 2.83×10¹³ |
| T4 | `x=10¹², q=105` | 3.6780×10⁻³ | 差 544× | 差 2.83×10¹³ |
| T5 | `x=10¹², q=105` | 3.6780×10⁻³ | 差 544× | 差 2.83×10¹³ |
| T6 | `x=10¹², q=105` | 3.6780×10⁻³ | 差 544× | 差 2.83×10¹³ |

（T1/T2 的最坏点取自左端点 `x=8·10⁹`、最大模数 `q=30`：`√x/(840·log x·log²(2qx))=6.4546e-3`；
T3–T6 取自右端点 `x=10¹²`、`q=105`：`(4√x+log x)/(√x·log²(2qx))=3.6780e-3`。
完整数值表见 `reproduce.out` §2。）

### 2b. 逐点数值表（题 1/2 的容许 C 上界）

| x \ q | 3 | 5 | 30 |
|---|---|---|---|
| 8·10⁹ | 7.7198e-3 | 7.4088e-3 | **6.4546e-3** |
| 10¹⁰ | 8.3943e-3 | 8.0591e-3 | 7.0294e-3 |
| 10¹¹ | 2.0208e-2 | 1.9468e-2 | 1.7169e-2 |
| 5·10¹¹ | 3.7860e-2 | 3.6549e-2 | 3.2450e-2 |
| 10¹² | 4.9769e-2 | 4.8085e-2 | 4.2807e-2 |

题 3–6 的容许 C 上界：`x=10¹¹` 时 q=3: 5.4386e-3、q=105: 4.2509e-3；
`x=5·10¹¹`: 4.8462e-3 / 3.8376e-3；`x=10¹²`: 4.6206e-3 / **3.6780e-3**。

### 2c. 为什么 `C>2` 就注定失败（结构性论证）

`log²(2qx)` 在目标区间里最小也是 `log²(2·3·8·10⁹)≈(24.6)²≈605`，
所以 `C>2` 的界已经是 `≥1210·√x`，而 T1/T2 允许的是 `≤4.67√x`（x=8·10⁹），
T3–T6 允许 `≤4√x`（x=10¹² 处 `log²≈1088`，`2·1088=2176 √x` vs `4√x`）。
**即：这条定理的 `log²` 形状 + 证明常数恒 >2，与 `4√x` 强度差了 300~550 倍的“形状税”，
再乘上实际常数 1.04×10¹¹，总共差 13~14 个数量级。** 这与题型无关，是定理本身强度不够。

---

## 3. 步骤 3：仓内/白名单里更紧的已验证件——逐条核验结果

检索范围：本地快照 `goldbach-proofs/lean/Conjectures/**`（46k 个 .lean 全源码）+
最新白名单 `https://www.goldbach.tech/verified-imports.json`（6,649 个可 import 模块，存
`proofs/atom-hunt/ap/cache/vi-20261204.json`）+ main 分支 2026-12-03 文件树（`proofs/atom-hunt/ap/cache/tree-main.json`）。

### 3a. 显式常数 AP-ψ 界（唯一真正可用的一件）

**`Conjectures.Goldbach.GmUnsmoothPsiAp`**（文件 `Conjectures/Goldbach/GmUnsmoothPsiAp.lean:7767`，7,786 行；已在白名单）：

```lean
hGRH : (∀ (N) [NeZero N] (χ : DirichletCharacter ℂ N) (s),
          1/2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → LFunction χ s ≠ 0)        -- = Main.LFunction_ne_zero_of_half_lt_re
→ ∀ (x : ℝ) (d a : ℕ), 100 ≤ x → 3 ≤ d → Nat.Coprime a d →
  |Σ_{n≤⌊x⌋, n≡a mod d} Λ(n) − x/φ(d)|
  ≤ √x · ( log²x/(8π) + log d·log x/(2π) + (3/4)·log x + (1/2)·log d )
```
这是 **Grenié–Molteni 2019 Cor.1** 的显式常数 GRH 界，前件正好是新开放的 GRH（可无条件实例化）。
**但它对 6 条题不够**（把 `√x·系数` 与目标 RHS 对比，见 `reproduce.out` §4）：

| 点 | GM 系数 | T1/T2 允许系数 | 差 | T3–T6 允许系数 | 差 |
|---|---|---|---|---|---|
| x=8·10⁹, q=30 | 51.83 | 4.670 | 11.10× | 4.0003 | **12.96×** |
| x=10¹⁰, q=30 | 52.53 | 5.170 | 10.16× | 4.0002 | 13.13× |
| x=10¹¹, q=30 | 59.93 | 14.863 | 4.03× | 4.0001 | 14.98× |
| x=10¹¹, q=105 | 65.61 | 14.863 | 4.41× | 4.0001 | 16.40× |
| x=5·10¹¹, q=105 | 71.36 | 31.249 | 2.28× | 4.0000 | 17.84× |
| x=10¹², q=3 | 56.48 | 43.085 | **1.31×** | 4.0000 | 14.12× |
| x=10¹², q=30 | 67.76 | 43.085 | 1.57× | 4.0000 | 16.94× |
| x=10¹², q=105 | 73.89 | 43.085 | 1.72× | 4.0000 | 18.47× |

即 T1/T2 最接近（最好点还差 1.31×），T3–T6 差 12.4–18.5×。**全部仍不可证。**
（相关机件同在白名单：`GmSmoothedExplicitFormula:6953`、`GmDirichletZeroCount`、
`GmSmoothingKernelMellin`、`GmPrimitiveEulerLoss`——都是上面这一件的中间件，未提供更紧的最终界。）

### 3b. 其余“显式常数”候选（逐条给出精确陈述/为何无用）

| 模块（文件:行） | 精确陈述（压缩） | 是否够用 |
|---|---|---|
| `Conjectures.Goldbach.FixedApBmorClassical`（main 分支，白名单；`FixedApBmorClassical.lean`） | `∃ C c X>0, X=exp 144, ∀ 3≤q≤105, (a,q)=1, n≥⌈X⌉: `\|E(n;q,a)\| ≤ C·n·exp(−c√(log n))`` | **无用**：阈值 `e^{144}≈3.6×10^{62}`，本区间 (≤10¹²) 不覆盖；且 `C=C₀·22501/e^{66}` 仍继承未定 `C₀` |
| `Conjectures.Goldbach.FixedApBmorReduction`（`FixedApBmorReduction.lean:136`，白名单） | `ExplicitAPBound → (FR-7022 …)`；其中 `ExplicitAPBound` 正是 BMOR Thm 1.1 q≤105 形式的 `\|E\|≤n/(840 log n)`（8e9≤n） | **前件未证**——它就是父题 `L-goldbach-fixed-ap-bmor-psi` 本身；归约只把 6 条题变回父题 |
| `Conjectures.Goldbach.RhSchoenfeldPsi`（`:15491`，15,498 行，白名单） | `RH → ∀x≥73.2, \|Σ_{n≤⌊x⌋}Λ(n) − x\| ≤ √x·log²x/(8π)` | 只处理 q=1；不是 AP |
| `Conjectures.Goldbach.ZetaTruncatedExplicitPsi`（`:866`）、`ZetaZeroCountExplicit`、`RhZetaZeroSum`、`RhSchoenfeldPiAssembly` | ζ 的截断显式公式/零点计数/零点求和（q=1 工具链） | 同上：**只 q=1**；且仓内**没有任何 Dirichlet L 零点表**（见 §4） |
| `Conjectures.TwinPrimes.ApShortError`（`:4174`） | `GRH → ∃C>0, ∀X d odd, 短窗口加权孪生素数 AP 误差 ≤ C√X log²(2dX)` | 陈述对象是孪生素数窗口，不是 ψ(x;q,a) |
| `Conjectures.Goldbach.ApUnitsError` / `ApRefinement` | 单位类相位三角不等式 / AP 细分恒等式 | 纯初等机件 |
| `Conjectures.Goldbach.FrontierGrh*`（`FrontierGrhMediumZones:10440` 等） | GRH 下 Goldbach 主/次弧误差 | 与 AP-ψ 单类误差不同对象，且多为 ∃C·√x·log² 型 |

**没有找到**任何“显式常数 ≤ 4 的 AP-ψ 界”模块。最接近的三件分别是
`GrhProgressionError`（C≈1.04e11）、`GmUnsmoothPsiAp`（系数 51.8~73.9，需 ≤4）、
以及平台已证有限计算证书（仅覆盖 [8e9,1e10]）。

### 3c. 平台上已经证出来的 AP-ψ / ψ 证书（重要：决定“还差哪一段”）

从任务台逐条查证（`/api/task?lemma=…`，含 `proved` 字段）并核对 main 分支源码 + 白名单：

**已证（proved=True，且在 main 分支源码里，白名单可 import）**

| 任务 | 内容 | 文件（main） | 大小 |
|---|---|---|---|
| `L-goldbach-cut-6fbd0269e655c6778d9e1985` | **∀3≤q≤105, (a,q)=1, 8e9≤n≤10¹⁰：`\|E(n;q,a)\| ≤ 4√n + log n`**（聚合，仅 4.8KB） | `Conjectures/Cuts/Task6fbd0269….lean` | 4,884 B |
| └ `…c1e9ee5bea81cca90ce3166c` | q 偶且 4∣q，[8e9,10¹⁰]，4√n+log n | `…Taskc1e9ee5b….lean` | 1.92 MB |
| └ `…905e59908c9f54d37df87e29` / `…bffb98889c11e8449d94730c` | q≤52 奇素数 / 奇合数，[8e9,10¹⁰]，`4√n` | 两个证书 | 1.65 / 1.96 MB |
| └ `…d919199b287c202e8fb43263` / `…5a10b8e4b80a2d6024199469` | q 奇，[8e9,9·10⁹] / (9·10⁹,10¹⁰]，4√n+log n | 两个证书 | 1.69 / 1.90 MB |
| └ `…337d615f8aa953b0dd273b3b` | 奇模数偶类归约（初等） | 小件 | 5.1 KB |
| `…3205ff2d5b38013902bd26f0` / `…96d2f5bb548dc5db07d16d34` | 奇/偶模数聚合，[8e9,10¹⁰]，4√x+log x | 白名单 | — |
| `…04df4eba61dbdc71c27274b7` + `…9735a555a6e03c94a8c560af`（+ 4 个 0.35–2MB 证书） | **q=1：∀n∈[8e9,10¹²]，`\|ψ(n)−n\| ≤ 0.94√n`**（Büthe 常数 0.94） | 白名单 | 583 B / 1.4 KB |

**已证但不可 import**：`L-goldbach-cut-d388b4d4704c5d6d8f3b43da`（`proved=True`）：
`∀3≤q≤10, (a,q)=1, n≥8e9: \|E(n;q,a)\| ≤ n/(840 log n)`——但其模块 **不在白名单**
（`Conjectures.Cuts.Taskd388b4d4…` 查 `verified-imports.json` 为 False），提交时不可引用。

**未证（proved=False）**：`Taskf8f016…`（1e10–1e12，4√x+log x，正是本 6 题所需的“后半窗口”）、
`Task9b9154c5…`（8e9–5·10¹¹）、`Task667935a6…`（q∈[11,30]，n/(840log n)）、
`Taskb1330cef…`（q∈[31,105]）、`Taskd429e7b2…`（尾段 n≥10¹² 用 n/(3360 log n)）等。

**⇒ 关键结论**：已验证的 AP-ψ 证书只到 **10¹⁰**（或对 q≤10 到全区间，但不可 import）；
T1/T2 需要 `[1e10, 1e12]` 的 `x/(840 log x)`，T3–T6 需要 `(1e11,1e12]` 的 `4√x+log x`，
**这段没有任何已证件**。这不是表述/端点问题，是实质性缺口。

---

## 4. 步骤 4：如果自建，需要什么？量化不可行性

### 4a. 路线 A：GRH + 显式公式 + L 函数零点显式表

标准型（对每个特征 χ mod q，GRH 下）

```
ψ(x;χ) = δ_{χ=1}·x − Σ_ρ x^ρ/ρ + O(log(qx)),
ψ(x;q,a) − x/φ(q) = (1/φ(q)) Σ_{χ≠1} χ̄(a) ψ(x;χ) + (ψ(x)−x)/φ(q).
```

**A1（尖锐截断）**：截断显式公式误差 `≪ x·log²(xT)/T`。要 ≤4√x 需
`T ≥ √x·log²(xT)/4`；在 `x=10¹²` 时 `T≳1.9×10⁸`，每个 L 函数零点数
`N(T)≈(T/π)log(qT/2π)≈1.3×10⁹`，q≤105 共约 3,347 个特征 ⇒ 需 **≈4×10¹² 个零点值**。

**A2（对数窗平滑折中）**：取对数尺度窗宽 `h≈3/√x`（平滑偏差 ~`x·h ≈ 3√x`），
零点权衰减到高度 `T≈1/h` ⇒ `x=10¹²` 时 `T≈3.3×10⁵`，`≈1.65×10⁶` 零点/特征，
q≤105 全体 **≈5.5×10⁹ 个零点值**。即便如此仍需把每个 `x^ρ/ρ` 对**连续 x 区间**求 sup——
即需要每个零点在 x∈[10¹¹,10¹²] 上的相位覆盖论证（区间算术或等价分划），工作量再乘一个量级。

**仓内零点表状态（已核实）**：`Migrated/lsernau/grh-lean/grh_show_term/**` 的 805 个 GRH
源文件中**没有任何显式零点表/数据文件**（文件树里 zero-table 类数据 0 个；`New/Reduction/Zeros/`
三文件是 PNT 型解析论证，不含零点数值）；main 分支全树也没有（唯一 2.4MB 的
`pure_grh_quad_lp_witness.json` 属 `Migrated/Visio-Vanitas`，是二次型 LP 证书，与 Dirichlet 零点无关）。
⇒ 走这条路线必须先从外部（Büthe/Broadbent/Platt 表）导入并**在 Lean 里重验**上亿个零点：
即使只上 T=3.3×10⁵、5.5×10⁹ 个零点值，单文件 ≤2 MiB 的上限下也差 **≈3~4 个数量级**，
更不必说内核重验的时间。

### 4b. 路线 B：像已证 [8e9,10¹⁰] 证书那样做 kernel 级有限计算

已证证书的做法（本地已下载核对，见 `certs/`）：
`Conjectures/Cuts/Taskd919199b287c202e8fb43263.lean` 等用 2160/393216 步长、R_Y/S_Y 分桶、
`LogTableOK`（512 项 log2 查表用 `decide +kernel` 验）、chunk 覆盖器 `natEvery` 等，
把 **2×10⁹ 长区间**全部扫过并在 kernel 里核验；5 个大模块共 9,116,653 B ≈ **8.69 MiB**，
每文件都逼近 2 MiB 上限，官方 kernel 时限 20 min/次（这批已是极限工程）。

| 目标区间（T1/T2 需扣掉已证的 [8e9,10¹⁰]） | 区间长 | 相对已证窗口 | 线性外推源码量 | 线性外推 kernel 时间 |
|---|---|---|---|---|
| `[10¹⁰,10¹²]`（T1/T2 剩余段） | 9.9×10¹¹ | **495×** | ≈4.2 GiB | ≈100min×495 ≈ 800 h |
| `[10¹¹,10¹²]`（T3/T5/T6） | 9×10¹¹ | **450×** | ≈3.8 GiB | ≈730 h |
| `[5×10¹¹,10¹²]`（T4） | 5×10¹¹ | **250×** | ≈2.1 GiB | ≈400 h |

即：**单文件 ≤2 MiB 差 3 个数量级，kernel 时限差 2~3 个数量级**；
退一步即使把区间切成 250~495 个 cut 任务，本 6 题本身是 0-claim 叶子（`takes_cuts:false`），
提交只能给**一个** ≤2 MiB 的文件，无法这样拆。
（另一条“混合路线 C”：用已证 [8e9,10¹⁰] 证书 + 对 [10¹⁰,10¹²] 用解析尾界——
但可用的最好尾界就是 §3a 的 GM 界，在该段仍差 1.31~1.57 倍（q≤30 最优情形），
要补上这 1.3 倍仍须回到路线 A 的零点精细计算。）

**结论：两条自建路线在本环境（2 MiB/文件、20 min kernel、16 GiB、单机单 Lean）下均不可行。**
量化：路线 A 差 3~4 个数量级（零点表的规模）；路线 B 差 2.5~3 个数量级（文件与时间）。

---

## 5. 每条题最终判定

| 题 | 判定 | 与 `GrhProgressionError` 差距 | 与最佳已证显式件 `GmUnsmoothPsiAp` 差距 | 缺哪一段 |
|---|---|---|---|---|
| T1 `67e91b` | **不可证**（现有已验证件） | ≥310×（仅 `C>2`），实际 **1.61×10¹³×** | 11.1×（最坏点）/ 1.31×（最好点） | `[10¹⁰,10¹²]` 的 `x/(840log x)` AP 界 |
| T2 `85ed6f` | **不可证** | 同上 | 同上 | 同上 |
| T3 `7aebf8` | **不可证** | ≥544×，实际 **2.83×10¹³×** | **12.4×~18.5×** | `(10¹¹,10¹²]` 的 `4√x+log x` |
| T4 `26840b` | **不可证** | 同 T3 | 同 T3（12.4×~18.5×） | `[5·10¹¹,10¹²]` 的 `4√x+log x` |
| T5 `64cebb` | **不可证** | 同 T3 | 同 T3 | `(10¹¹,10¹²]` 的 `4√x+log x` |
| T6 `16ec3b` | **不可证** | 同 T3 | 同 T3 | 同上 |

> 注意“不可证”的口径：**不是数学上不成立**（BMOR Thm 1.1 / 题面 4√x 型界是文献结果，
> 平台也有 [8e9,10¹⁰] 段的机器证书，故这些陈述几乎肯定为真），而是
> **在当前已验证模块 + 新 GRH + 本环境提交约束下推不出来**，量化差距如上。

---

## 6. 关于 Lean 交付

- 本任务**未写 Lean 文件**：6 条无一可证，写“骨架”没有意义（`PROBLEM.md` 已按闸门规则记录卡点与量化）。
- 另有一项**本机事实**需要记录：本地 `.lake/build/lib/lean/` 只有 `Main` 闭包（803 模块），
  **`Conjectures.Goldbach.GrhProgressionError` / `GmUnsmoothPsiAp` / `RhSchoenfeldPsi` /
  `FixedApBmorReduction` 等的 `.olean` 均不存在**（已逐个 `test -f` 核实为 MISS）。
  因此在本机想做任何“调用这些定理”的 Lean 探针，都要先把 3,900~7,800 行的模块从源码重编
  （含 3M heartbeat 的 `uniform_smoothed_dirichlet_estimate`），而编译前需满足
  available ≥ 4000 MB 且无其他 lean 进程——本任务期间 available 只有 820~3209 MB（全机
  used 8.7~11 GB，swap 3.7 GB），不满足 BRIEF 的编译门槛，故未冒险编译。
  该步骤对判定没有增量信息（C 的追出是纯符号展开，见 §1）。

---

## 7. 证据文件与复现

```
proofs/atom-hunt/ap/
├── AP-ANALYSIS.md                  # 本文件
├── PROBLEM.md                      # 卡点+量化（闸门规则要求）
├── STATUS.md                       # 进度流水
├── reproduce.py / reproduce.out    # 本文所有数字的自包含复现（纯 python，无网络）
├── numbers.txt                     # 关键数字汇总
├── bmor.pdf                        # Bennett–Martin–O'Bryant–Rechnitzer (IJM 2018) 原文（父题 source）
└── certs/                          # 已证 [8e9,10^10] 证书与 q=1 0.94 证书的本地样本（证据）
    ├── Task6fbd0269e655c6778d9e1985.lean   (4.9 KB, 聚合)
    ├── Task337d615f8aa953b0dd273b3b.lean   (5.1 KB, 奇偶归约)
    ├── Taskc1e9ee5bea81cca90ce3166c.lean   (1.92 MB, 4|q 证书)
    ├── Taskd919199b287c202e8fb43263.lean   (1.69 MB, q 奇下半证书)
    ├── Task04df4eba61dbdc71c27274b7.lean   (583 B, q=1 Büthe 0.94 下段)
    └── Task9735a555a6e03c94a8c560af.lean   (1.4 KB, q=1 Büthe 0.94 上段 [1e11,1e12])
```

关键命令：

```bash
WS=/home/yanshiqwq/.dsh/storages/session-workspaces/20261130-101938-59fd
python3 $WS/proofs/atom-hunt/ap/reproduce.py
# 任务原文（6 条）：
for f in $WS/.cache/r5/api/*.json; do python3 -c "import json,sys;d=json.load(open('$f'));print(d['id'],d['points'])"; done
# 常数链行号：
grep -n "refine ⟨\|^theorem norm_logDeriv_regularizedL_le\|^theorem jensen_diskDivisor_bound\|^theorem dirichlet_contour_bounds\|^theorem norm_left_vertical_integral_le\|^theorem uniform_smoothed_dirichlet" \
  $WS/goldbach-proofs/lean/Conjectures/Goldbach/GrhProgressionError.lean
```

## 8. 给 lead 的两个可选后续

1. 若平台侧能放宽“提交文件 ≤2 MiB / kernel 20 min / 允许把叶子题再切成 cut”任一条，
   路线 B 在 **250–495 个 cert 子块**规模上有理论可行性（成本约 400–800 GPU/CPU·小时级，
   且需按已证证书的工程模式复刻）；否则不要碰。
2. 若目标是“最小改动拿下一条”：T1/T2 的理论最优路线是用 GM 界 + 精细零点修正常数
   （最好点只差 1.31×），但需要 Dirichlet L 零点表（≥10⁵ 高度、≥10⁶ 零点量级），
   仓内没有、需外部导入并在 Lean 重验 ⇒ 仍是路线 A，不划算。
