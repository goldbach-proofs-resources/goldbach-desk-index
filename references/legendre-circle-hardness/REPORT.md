# `L-legendre-circle-central-gain` 攻坚报告（第 1 轮）

> 日期：2026-12-05（CST）。对象：`legendre` 分站 `blue-circle` 路由的 `circle-central-gain`
> （API 快照：**285 分**，`points` 今天从 275/276 涨到 285；`imports=[]`, `depends_on=[]`）。
> 姿态：只读仓库 + 本地写 Lean/脚本；**未 claim、未 submit、未改 `goldbach-proofs` 工作树**。
> 所有编译在 `goldbach-proofs/lean` 的 `.lake` 依赖上完成（未写入仓库）。

---

## 0. 结论（先看这一段）

1. **这条题不能作为“引理”攻下：它比父题（勒让德猜想）更强。**
   我们已经把下面这件事做成了**可编译的 Lean 定理**（EXIT=0，见 §4）：
   ```
   central-gain（冻结陈述） + 已验证模块 Conjectures.Legendre.CirclePeripheralLoss
     ⇒  ∃ N, ∀ n ≥ N, ∃ p, p.Prime ∧ n² < p < (n+1)²
   ```
   也就是：**如果 `circle-central-gain` 被证明，那么勒让德猜想对充分大的 n 成立**。
   `peripheral-loss` 已在 main 且已进 `verified-imports`，所以这不是“条件式空转”：
   central-gain 是一句**蕴含父题开问题**的无条件命题。它只可能通过解决父题（或给出同样强的
   短区间素数下界）来证明。

2. **量化差距。** 中央弧积分有精确的离散形式（§2）：
   `central(n) = Σ_{m≤2n²} w(m)·Gn((m−n²)/n)`，数值上 `central(n) ≈ α·W_n + β·n`，
   其中 `W_n = Σ_{n²<m≤n²+2n, m prime} log m`（平方窗素数对数质量），
   `α = 2Si(4π)/π = 0.9499393398`，`β = 2−2α = 0.1001213205`。
   目标 `central ≥ 1.5n` 等价于（在窗外尾部平滑的模型下）
   ```
   W_n ≥ 1.4736506016·n     （= 73.68% 的 PNT 期望值 2n）
   ```
   对**每一个**充分大的 n。已知无条件最好的短区间素数定理（Baker–Harman–Pintz 2001）
   只覆盖长度 `x^{0.525}` 的区间；我们的窗长是 `2n = 2x^{1/2}`，**比 BHP 短 `x^{0.025}`**
   （在 `x=n²` 处就是 `n^{0.05}`），而且 BHP 只给“存在素数”，给不出 73.7% 的质量。
   RH 下的 Dudek–Grenié–Molteni 也只给 `O(√x log x)` 长度的窗，且同样只是存在性。
   换句话说：**缺的是一条“每个平方窗内素数对数质量 ≥ 1.47n”的显式下界；这正是开问题本身。**

3. **`peripheral-loss` 的机制不能反向复用。** 它的核心是
   `−peripheral ≤ Σ w(m)·max(0, Gn(x_m) − 1_window)`，右边只在“窗外正尾 + 窗内过冲”上非零，
   而这两块都只需 **Selberg 上筛**（`unit_interval_log_prime_bound ≤ 5n`、
   `short_interval_log_prime_bound ≤ (4+ε)δn`）就能压住。central-gain 要的是**下界**
   （素数质量的下界），这是筛法的奇偶性障碍（parity problem）：上筛给不了正的下界，
   下筛 `f(s)` 在素数段恒为 0。方向完全相反。

4. **两条 RH 带题（各 285 分）**也不是同一框架：它们属于显式公式的**带符号零点和**，
   现有已验证工具 `Conjectures.Goldbach.RhZetaZeroSum` 只给绝对值界 `‖Σ a(ρ)x^ρ‖ ≤ √x Σ‖a‖`
   （在本题归一化下是 `O(log n)`），而题目要 `≤ 1/2`、`≤ 1/4`，需要 `~log n` 倍的相位抵消；
   且两条合起来 ≤3/4 会给出 RH 条件下 `2√x` 窗的素数（比 DGM 的 `O(√x log x)` 强一个 log）。
   结论：条件式题目，但所需数学同样是新的短区间素数定理，不是形式化缺口。

**建议：不要 claim `circle-central-gain`。** 它不会给分，只会把一个 285 分题变成“需要先解决
`L-legendre-endpoint`（父题）”。细节、证据与复现命令见下。

---

## 1. 已读材料与 `CirclePeripheralLoss` 的机制

### 1.1 材料清单

| 材料 | 位置／版本 | 用途 |
|---|---|---|
| `CirclePeripheralLoss.lean` | main `06cf82f185`（luo-xiaohui 2026-12-05T04:16:06Z 验证），raw 3283 行；`verified-imports` 已收录 | 唯一可复用的同族基础设施 |
| `LegendreOpening.lean` | 落盘 `proofs/atom-hunt/legendre/cache/LegendreOpening.lean`（118 行） | `fromRoughTwo`/`fromRoughFour`/`fromFiniteAndTail` 归约；与圆法无关 |
| 开题审核 | `research/notes/legendre-opening.md` | 6 条蓝队路线的设计意图 |
| 设计笔记 | `research/勒让德猜想.md`（394 行） | 「相邻平方上的显式公式」「圆法」「红队 A 圆法相位」 |
| 路由/任务 JSON | `research/problems/legendre/routes/blue-circle/**`、API `/problems/legendre/api/task?lemma=…` | 冻结陈述与 brief |

又：`CircleCentralGain.lean` 在 main 上 **404**（`lean/Conjectures/Legendre/CircleCentralGain.lean` 尚不存在），
所以本题的可执行语义只有 API 里的冻结 `statement`。

### 1.2 `CirclePeripheralLoss.lean` 的架构（行号以落盘 raw 为准）

文件分四层：

**(A) Fejér 核与 `S/G`（1–230 行）**
```lean
s  : ℝ → ℝ := fun t => 2 * ∫ u in 0..1, cos (2π t u)      -- = sin(2πt)/(πt), s 0 = 2
S  : ℝ → ℝ := fun x => ∫ t in 0..x, s t                    -- S(±∞)=±1/2
G  : ℝ → ℝ := fun v => S v − S (v−2)                       -- 窗核的连续化
```
关键显式事实：`s_eq_sin_div` (:44)、`s_lipschitz` (:134)、`G` 的导数/二阶导界
(`hasDerivAt_G` :204、`G_second_abs_le` :219)、`G_abs_le` (`|G|≤4`, :2630)、
`Gn_sub_G_le`（`|Gn n v − G v| ≤ 4π/n`，:2638）。
以及有限计算得到的过冲界（`positive_trapezoid_grid` 系列，:1371 起）：
```
overshoot_in_le   : ∫_0^2 max 0 (G v − 1) ≤ 0.0736                (:1448)
overshoot_out_le  : ∫_0^x max 0 (G(v+2)−G v) ≤ 0.088 (x≥16)       (:1517)
overshoot_total_le: ∫_{−B}^{B} max 0 (G v − 1_{(0,2)}(v)) ≤ 0.2494 (B≥18)  (:1521)
```
这些是 `norm_num`/梯形公式 + 整数节点表核出来的，**不依赖素数分布**。

**(B) Selberg 上筛（1568–2313 行）**
```
G_sieve / U_sieve / lam             — Selberg 权的构造 (:1570 起)
selberg_diagonalization             (:1928)
selberg_prime_count_upper           (:2067)   -- 上界，不是下界
short_interval_log_prime_bound (δ,ε) : ∃N, ∀n≥N, ∀X≤2n²,
    Σ_{X<m≤X+⌊δn⌋, m prime} log m ≤ (4+ε)δn      (:2168)
unit_interval_log_prime_bound       : 同式 δ=1 时 ≤ 5n        (:2298)
```
注意：这是**素数计数的上界**（`selberg_prime_count_upper` 原名如此）。文件里没有、
也不可能从这些引理推出素数的正下界。

**(C) 圆法离散化与 loss 归约（2315–2500 行）**
```
Gn n v := (1/n) * Σ_{r=1}^{2n} s (v − r/n)                       (:2315)
squareWindow n := Finset.Ioc (n^2) (n^2+2n)                     (:2334)
circleIntegrand n t := Re(F·D)                                   (:2339)  -- 即冻结陈述的 f
integral_circle_full   : ∫_{−1/2}^{1/2} f = Σ_{m∈window} w(m)     (:2416)  -- 正交性
integral_circle_central: ∫_{−1/n}^{1/n} f = Σ_m w(m)·Gn((m−n²)/n) (:2432)
discreteExcess n m     := max 0 (Gn (...) − 1_{m∈window})         (:2458)
circle_loss_le_sum     : −peripheral ≤ Σ_m w(m)·discreteExcess    (:2461)
```
`circle_loss_le_sum` 是全部机制的核心：把“中央弧外的负贡献”转成**一个非负离散和**，
且 `1_window` 的项只减不增——于是取 `max(0,·)` 后只需上界。

**(D) 三段拆分 + 收尾（2600–3283 行）**
把 m 轴拆成 `[1,(n−4000)n]`、`[(n−4000)n,(n+4002)n]`、`[(n+4002)n,2n²]`：
- 左/右远尾：`Gn_far`（:2616，`|Gn(k/n)| ≤ n²/(πM²)`）→ `excess_far`（:2681）→
  `tail_block_le`（:2719）→ `left_tail_le`/`right_tail_le`（:2751/:2813），
  用 `unit_interval_log_prime_bound`（5n/段）把质量吃掉；
- 中段：连续化 + 离散误差 + `overshoot_in/out` + 有限计算（`middle_*` :3042–:3200）；
- 最终 `eventual_circle_loss`（:3206）给出 `∃N=10^14` 起的 `−n ≤ peripheral`；
  末行 `Conjectures.Legendre.CirclePeripheralLoss`（:3271）。

### 1.3 它到底证了什么、常数有多松

- 证明的是 **`peripheral ≥ −n`**（loss 的“正部”≤ n），不是 loss ≈ 0。
- 数值上 loss 极小：我们算得 `peripheral/n = +0.0040` (n=1000)、`−0.0068` (n=3000)；
  即已证常数 `−n` 比真值松 **100–250 倍**。这个松量对 central-gain 没有帮助
  （方向相反，且 central 需要的是下界）。

---

## 2. `circle-central-gain` 的展开与量化

### 2.1 精确离散形式

冻结陈述（`w(m)=log m` 若 m 素数，否则 0）：
```
central(n) := ∫_{−1/n}^{1/n} Re(F_n(t)·D_n(t)) dt
            = Σ_{m≤2n²} w(m) · Gn((m−n²)/n)          （把 F 展开后逐项积分，等价于 :2432）
            = W_n − peripheral(n),   W_n := Σ_{m∈window} w(m)
```
其中 `Gn(v) = (1/n)Σ_{r=1}^{2n} s(v−r/n)`，且 `Gn → G`（连续化，误差 `O(1/n)`）。

同时由正交性 `∫_{−1/2}^{1/2} f = W_n`，所以
```
central + peripheral = W_n      （这是平台“两题相加 ≥ n/2 质量”的精确来源）
```

### 2.2 主项常数

把素数分布视为密度 `1/log m`（即 `W_n ≈ 2n`、窗外质量按 `2n²` 的总质量摊平），
并令 `x = (m−n²)/n`，则
```
central(n) ≈ n·∫_{−n}^{n} G(v) dv = α·W_n + β·n
α = T(2) = 2·Si(4π)/π = 0.9499393397673102        （窗内平均核权）
∫_0^2 G = 2α = 1.8998786795346203
β = 2 − 2α = 0.10012132046537969                 （窗外两侧尾贡献）
```
窗内 `G` 的范围是 `G(0)=G(2)=Si(4π)/π = 0.4749697`（最小）到
`G(0.5)=G(1.5)=1.1225831`（最大，>1；这正是 `overshoot_in_le` 存在的原因），
`G(1)=0.9028233`，平均 0.9499393。

**目标 `1.5n` 的阈值：**
```
central ≥ 1.5n  ⇔  W_n ≥ (1.5 − β)/α · n = 1.4736506016·n
```
即平方窗素数对数质量要达到 PNT 期望 `2n` 的 **73.68%**。

数值验证（精确 k-空间求和，`scripts/central_num.py`、`exact_large.py`）：

| n | central | W_n | central/n | W_n/n | αW+βn | 偏差 |
|---|---|---|---|---|---|---|
| 30 | 53.6568 | 54.6846 | 1.7886 | 1.8228 | 54.9507 | −1.29 |
| 100 | 203.7978 | 212.0833 | 2.0380 | 2.1208 | 211.4784 | −7.68 |
| 1000 | 2096.1203 | 2100.1081 | 2.0961 | 2.1001 | 2095.0966 | +1.02 |
| 3000 | 5464.7257 | 5444.4448 | 1.8216 | 1.8148 | 5472.2563 | −7.53 |
| 10000 | 19821.5045 | 19912.8620 | 1.9822 | 1.9913 | 19917.2242 | −95.7 |

小 n 确实有违反 `1.5n` 的项（`n = 5, 9, 14, 80`；n=80 时 central/n=1.4923），
所以阈值 N 不能小；但 `∀ n ≥ N` 的证明才是问题所在。

### 2.3 数值扫描：真值离 1.5n 有多远？

对 `3 ≤ n ≤ 10^4` 用筛出的素数和前缀和计算 `W_n`（`scripts/wscan.py`）：

- 全区间最小 `W_n/n = 1.3603`（n=5）；`W_n/n < 1.5` 只有 n=5,9,14 三个；
- 最后一个 `W_n/n < 1.6` 是 **n=696**；
- 在 `700 ≤ n ≤ 10^4`：`min W_n/n = 1.70370`（n=2456），
  对应预测 `central/n = 1.71853`；**没有一项 < 1.5**；
- 预测值 `αW_n/n+β` 的 1% 分位 1.863、中位 2.000、99% 分位 2.140。

也就是说：**题目真值离边界有 ~0.22n 的余量，但要用证明拿到它，就必须拿到
`W_n ≥ 1.47n` 这条素数下界。** 经验上 `W_n/n` 相对 2n 的标准差约
`2√(log n/n)`（n=10^4 时 6%），要跌到 1.4736 在 n=10^4 处约需 4.4σ（且随 n 增大迅速拉开），基本不可能发生；
这解释了为什么题目“看起来真、但证不了”。

### 2.4 为什么“点向下界”也不行（量化）

即使知道 `W_n`（例如 `W_n ≥ 2n`），单靠 `Gn` 在窗内的**逐点**下界也推不出 1.5n：
- `min_{[0,2]} G = 0.4749697`，所以只会得到 `central ≥ 0.4749697·W_n −
  (窗外负部)`；在 `W_n = 2.1n` 时也只有 `0.99744n < 1.5n`。
- 要拿到 1.5n，必须用到素数在窗内**对着 `G` 的一阶矩**（平均权重 0.95 而不是 0.47），
  即平方窗内的短区间 PNT 型信息（两个矩，不是只一个总质量）。

---

## 3. 为什么 `peripheral-loss` 的机制不能反向用

### 3.1 方向性

`circle_loss_le_sum`（:2461）给出
```
−peripheral ≤ Σ_m w(m)·max(0, Gn(x_m) − 1_{m∈window})
```
右边非零只可能来自：
(i) 窗外 `Gn > 0` 的正尾（真值 ~0.05n 每侧，上筛 5n/段足够压）；
(ii) 窗内 `Gn > 1` 的小过冲（`overshoot_in_le ≤ 0.0736`）。
这两块都是**“非负数求和”**，用 Selberg 上界就能封顶。

central-gain 要的是 `Σ w(m)Gn(x_m) ≥ 1.5n`，即**带权素数质量的正下界**：
- Selberg 上筛：只给 `Σ_{区间} log p ≤ C·长度`；
- Selberg 下筛：一维线性筛下函数在素数段（`log D/log z < 2`）**恒为 0**
  （设计笔记 §「筛法的输入能否区分素数与幸存合数」）；
- 奇偶性障碍（parity problem）：任何只用“筛条件 + 除数余项”的论证都无法把
  素数从 `Ω=2` 的合数中分出来。central-gain 要求的是素数，所以过不去。

### 3.2 形式化硬度定理（本轮的核心交付）

`proofs/atom-hunt/legendre-circle/lean/CentralGainHardness.lean`（241 行，自包含 +
`import CirclePeripheralLoss`）证明：

```lean
theorem window_mass_of_central_gain (hC : CentralGain) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N, (1/2 : ℝ) * n ≤ ∑ m ∈ squareWindow n, circleWeight m

theorem central_gain_implies_endpoint (hC : CentralGain) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ p : ℕ, p.Prime ∧ n^2 < p ∧ p < (n+1)^2
```

证明骨架（全部用已证事实，无新假设）：
1. 由 `peripheralLoss_verified`（即已验证模块的定理）取 `Np`；
2. 由 `hC` 取 `Nc`；对 `n ≥ max`，`∫_full f = ∫_central f + ∫_peripheral f ≥ 1.5n − n = 0.5n`；
3. `integral_f_full`（正交性）：`∫_full f = Σ_{m∈window} w(m)`；
4. 若窗内无素数，右边 = 0，与 `0.5n > 0` 矛盾；于是 `n² < p < (n+1)²`。

**含义：** central-gain 是一个**比父题更强**的命题。它不能作为“通往 endpoint 的引理”
被单独解决；任何 central-gain 的证明都自动给出 Legendre 对充分大 n 的证明。

> 这也解释了平台 brief 里“两题相加给每个充分大的窗至少 n/2 的对数质量”：
> 我们形式化了 `0.5n ≤ W_n` 这一步，且它已经足以推出端点。

### 3.3 与 triage 旧判断的关系

旧 triage 把本题判为“研究级”，理由是“要 ≥1.5n 即要求平方窗素数质量达期望的 3/4”。
本轮把这个判断**精确化并加强**：
- 精确阈值：`W_n/n ≥ 1.47365`（73.68%）；
- 不是“可能很难”，而是**逻辑上蕴含父题**（已形式化）；
- 因此它不是 5 天/单文件能碰的目标，除非同时解决 `L-legendre-endpoint`。

---

## 4. 尝试记录（编译回执、数值、失败原因）

### 4.1 环境与方法

- Lean：`/usr/local/lean4-v4.36.0/bin/lean`（v4.36.0），依赖用 `goldbach-proofs/lean/.lake`
  的 Mathlib（pin `fc4f59e…`）/batteries/aesop/Qq/…；**不写仓库**，只用 `LEAN_PATH`
  指到仓库 `.lake/build/lib` 和本地 `build/`。
- `lake env lean` 会拒绝包目录外的输入文件（“input file must be contained in root directory”），
  所以改用直接调 `lean` + 手工 `LEAN_PATH`/`LD_LIBRARY_PATH`（脚本 `scripts/run_compile.sh`）。
- 峰值内存用 `/proc/<pid>/status:VmRSS` 每 2 s 采样（`run_compile.sh`）。

### 4.2 回执

| 文件 | 内容 | (EXIT, 时间, 峰值 RSS) |
|---|---|---|
| `lean/CirclePeripheralLoss.lean` | 从 main raw 拉下的 **3283 行已验证模块**，本地独立复编译 | **(0, 145 s, 6.98 GB)** |
| `lean/CentralGainHardness.lean` | 本报告的硬度定理（241 行；import 上面的 olean + Mathlib） | **(0, 44 s, 7.18 GB)**（交付目录复跑 7.31 GB） |
| `lean/StatementMatch.lean` | 用 `Iff.rfl` 核对 `CentralGain`/`PeripheralLoss` 与冻结陈述**定义上相同** | **(0, 40 s, 7.24 GB)** |
| `#print axioms` | `central_gain_implies_endpoint` / `window_mass_of_central_gain` / `peripheralLoss_verified` | 仅 **[propext, Classical.choice, Quot.sound]**（输出在 `receipts/axioms.txt`） |

编译命令（可复现）：
```bash
WS=/home/yanshiqwq/.dsh/storages/session-workspaces/20261130-101938-59fd
cd $WS/proofs/atom-hunt/legendre-circle
# 见 scripts/run_compile.sh 内的 LEAN_PATH 构造；核心是：
$LEAN/bin/lean --tstack=400000 -o build/CirclePeripheralLoss.olean -i build/CirclePeripheralLoss.ilean lean/CirclePeripheralLoss.lean
$LEAN/bin/lean --tstack=400000 -o build/CentralGainHardness.olean -i build/CentralGainHardness.ilean lean/CentralGainHardness.lean
```
（`.olean/.ilean`（共 11 MB）已放在交付目录 `build/`，`lean` 直接以 `LEAN_PATH=build:…` 即可复跑；源码与日志在 `lean/`、`receipts/`。）

### 4.3 数值脚本

| 脚本 | 作用 | 结果 |
|---|---|---|
| `scripts/central_num.py` | k-空间精确求 central(n)、W_n | 表 §2.2；`central ≈ αW+βn` |
| `scripts/wscan.py` | n≤10^4 全扫 `W_n/n` | §2.3 的 min=1.7037@2456 |
| `scripts/exact_large.py` | n=1000/3000/10000 精确 central vs 预测 | 偏差 0.05%/0.14%/0.48% |
| `scripts/scan.py` | n=3..200 找违反 1.5n 的项 | n=5,9,14,80 |
| `scripts/tri_check.py` | 三角权素数和的显式公式主项核对（RH 题旁证） | 1±0.1（n≤30000） |
| `scripts/rh_check.py` | （早期错误尝试，记录在案）误把 `D_nψ` 当三角和；结果为 O(n²)，已废弃 | 仅作失败记录 |

### 4.4 明确失败的尝试

1. **“用 peripheral 的上筛直接给 central 下界”**：做不到。上筛是 `≤`，且
   `max(0, Gn−1)` 的支撑在窗外；把它取反会变成 `Σ w·(1−Gn)` 的下界，恰好是
   “窗内质量下界”，回到奇偶性障碍。
2. **“由 `total = central + peripheral` 反推”**：`central = W_n − peripheral`；
   已验证的 `peripheral ≥ −n` 给出的是 `central ≤ W_n + n`（上界），不是下界；
   要下界需要 `W_n ≥ 1.5n + peripheral`，仍缺 `W_n` 的下界。
3. **“点向 `G` 下界 + Selberg 上界”**：`min G = 0.4749697`，即使 `W_n=2.1n`
   也只有 `0.997n`（§2.4），差 1.5 倍；必须用窗内一阶矩。
4. **Lean 复编译的坑**：`lake env lean` 拒绝包外路径；`/usr/bin/time` 不存在；
   直接用 `lean` 需要手工 `LEAN_PATH`（已解决，脚本化）。

---

## 5. `rh-central-zero-band` / `rh-upper-zero-band` 评估（各 285 分）

### 5.1 陈述

两题都形如
```
RiemannHypothesis → ∃ N, 3 ≤ N ∧ ∀ n ≥ N, Z n lo hi ≤ c
Z n lo hi := Re ( ∑ᶠ ρ, if riemannZeta ρ = 0 ∧ ρ.re = 1/2 ∧ lo < |ρ.im| ∧ |ρ.im| ≤ hi
                 then mult(ρ) * exp(ρ·log(n²)) * ((exp(ρ·log(1+1/n)) − 1)/ρ)^2 else 0 )
```
- central：`lo=n/log²n, hi=n, c=1/2`；upper：`lo=n, hi=n·log²n, c=1/4`。
- 这正是设计笔记里的三角权显式公式：`Z` 是零点和，
  主项 `D(1;u,h)=e^u(e^h−1)²=1`，平凡零点 `≤4h²=o(1)`；
  三角权素数质量 = `1 − Z_central − Z_upper − o(1)`。
  若两题合计 `≤3/4`，则每个大平方窗的三角权素数质量 `≥1/4−o(1)>0`，从而有素数。

### 5.2 和圆法框架的关系

**无关。** 它们不是 Fejér 核/矩形窗核的 `∫`，而是显式公式在零点侧的**带符号和**；
不存在“上筛/下筛”问题，问题是**零点相位 `e^{2iγ log n}` 的抵消**。

### 5.3 量化缺口

- 在 RH 下 `|e^{ρu}|=√x=n`；核 `|((e^{ρh}−1)/ρ)²| ≈ h²=1/n²`（`|γ|≤1/h=n`），
  所以每个零点项 `≈1/n`，带重数的零点数 `≈(n/2π)log n` ⇒ 绝对值和 `≍ log n`。
  这与设计笔记的“现有 RH 绝对值估计 `Cnh log(1/h)=O(log n)`”一致。
- 题目要 `≤1/2`（central）与 `≤1/4`（upper）；对充分大的 n，`O(log n)` 的界
  **已经超过目标**，所以必须证明 `~log n` 倍的**带符号抵消**——这是一个新的
  “RH 下短区间素数型”定理，而不是形式化缺口。
- 已验证库里能给的正是绝对值：`Conjectures.Goldbach.RhZetaZeroSum`
  ```
  RiemannHypothesis → ‖Σ_{s∈Z} a s · x^s‖ ≤ √x · Σ_{s∈Z} ‖a s‖
  ```
  它做不出符号。
- 两条题合起来若成立，会给出 **RH 条件下长度 `2√x` 的素数窗**；而当前 RH 下的
  纪录是 Dudek–Grenié–Molteni 的 `O(√x log x)`，题目要强一个 `log x`。
  这是文献级的提升（不是形式化工作量）。
- 数值旁证：三角权素数和 `T_n` 在 n≤30000 为 `1±0.1`（`scripts/tri_check.py`），
  即 `Z` 的真实值远小于 1/2——题目为真，但“真”不等于“可证”。

### 5.4 结论

- **判定**：两条都是“RH 条件式 + 需新短区间素数定理”，**研究级**；
  与 `circle` 的 Fejér 框架不能互用，但显式公式的**形式化**部分已经在库里
  （`ZetaTruncatedExplicitPsi`、`GmSmoothedExplicitFormula`、`ZetaZeroCountExplicit`、
  `RhZetaZeroSum` 均在 verified-imports；三角和恒等式本体的可导入版本在 `Migrated`，
  不是 verified-imports）。
- **不建议在 5 天内投**：需要的是数学突破（把 RH 条件窗从 `√x log x` 压到 `2√x` 并给出
  带符号质量），不是补引理。

---

## 6. 替代路线（如实）

### 6.1 对本分站的判断

| 目标 | 可达性 | 理由 |
|---|---|---|
| `circle-central-gain` | **不可达（除非解决父题）** | 本轮形式化：它 ⇒ Legendre endpoint |
| `circle-peripheral-loss` | 已完成 | main `06cf82f1`，verified-imports |
| `rh-central-zero-band` / `rh-upper-zero-band` | 研究级 | RH 条件下需新的带符号零点抵消 / 短区间素数定理 |
| `red-a-exact-divisor-model` | 构造型，但需筛主项（上一轮 triage） | 需要 Kuhn/线性筛的主项常数，不是“30 行” |
| 父题 `L-legendre-endpoint` | 公开猜想 | 全部路线的汇合点 |

### 6.2 若必须继续投入：三条“非本轮范围”的方向

1. **把 `CentralGainHardness.lean` 的思路反过来用**：如果平台/社区愿意接受
   “**central-gain ⇒ endpoint**”的负结果，可以把它作为 discussion #8139 的证据，
   阻止其他节点在这条 285 分题上空转——这是**唯一确定能节省算力**的动作。
   本轮未发（按任务书只读、不 claim/submit；评论是否发由 lead 决定）。
2. **若要分数，改投可构造的 red-A 题**（例如 `red-a-exact-divisor-model`）：
   它需要把 `Migrated` 的 Kuhn/线性筛主项剪进 ≤2 MiB 单文件（29,621 行，跨仓不可 import），
   工作量在“移植 + 剪闭包”，不在解析数论。这属于另一个子代理/回合的预算。
3. **RH 两题**：如果目标只是“拿 285 分”，需要先写出一篇“RH ⇒ 2√x 窗口素数”的论文级
   结果，再形式化；不建议。

### 6.3 下一轮可做（如果 lead 要求继续）

- 不再重复推导 central ⇔ W_n；已形式化。
- 若 lead 希望把 `central-gain` 的**条件版本**也形式化（假设 `W_n ≥ 1.47365n` 且窗外尾部
  有上界），需要把 `CirclePeripheralLoss` 的私有 `Gn`/`excess` 机制复制成公开模块；
  但这只会得到一个“条件定理”，对平台 submitted proof 无用。
- 若 lead 决定向平台反馈：建议把“central-gain implies endpoint”作为 #8139 的 comment，
  附本报告与 Lean 文件。

---

## 附录 A：关键常数与推导

```
s(t) = sin(2πt)/(πt),  s(0)=2
S(x) = ∫_0^x s = Si(2πx)/π
G(v) = S(v) − S(v−2)
Gn(v) = (1/n)Σ_{r=1}^{2n} s(v − r/n),   |Gn(v) − G(v)| ≤ 4π/n
central(n) = Σ_{m≤2n²} w(m)·Gn((m−n²)/n)
peripheral(n) = ∫_{−1/2}^{−1/n} f + ∫_{1/n}^{1/2} f = W_n − central(n)
α = ∫_0^2 G / 2 = 2Si(4π)/π = 0.9499393397673102
β = ∫_{outside} G / 1 = 2 − 2α = 0.10012132046537969
阈值：  central ≥ 1.5n  ⇔  W_n/n ≥ (1.5 − β)/α = 1.4736506016
min G on [0,2] = G(0)=G(2) = Si(4π)/π = 0.4749696699
max G on [0,2] = G(0.5)=G(1.5) = 1.1225831099
G(1) = 0.9028233336
```

## 附录 B：证据索引

| 证据 | 路径/命令 |
|---|---|
| 冻结陈述（central，285 分） | `curl -sSL "https://www.movan.tech/goldbach/problems/legendre/api/task?lemma=L-legendre-circle-central-gain"` → `data/task-central-gain.json` |
| peripheral 已验证 | 同上 `…L-legendre-circle-peripheral-loss` → `proved:true`；main commit `06cf82f185` |
| 已验证清单（含 peripheral） | `https://www.movan.tech/goldbach/verified-imports.json`（2026-12-05 6702 条；`Conjectures.Legendre.CirclePeripheralLoss` 在列） |
| 已验证源码 | `lean/CirclePeripheralLoss.lean`（main raw，3283 行） |
| 本地复编译回执 | `receipts/`（空日志 = 成功；EXIT/耗时/RSS 由 `run_compile.sh` 打印，见 §4.2） |
| 硬度定理 | `lean/CentralGainHardness.lean`；冻结陈述匹配 `lean/StatementMatch.lean`；`#print axioms` 输出见 `receipts/axioms.txt` |
| 数值 | `scripts/*.py`，数据 `data/scan_small.json`、`data/wn_ratio.npy`（生成于 `proofs/atom-hunt/legendre/circle/`） |
| 设计笔记 | `research/勒让德猜想.md`（`proofs/atom-hunt/legendre/cache/research__勒让德猜想.md`）§「相邻平方上的显式公式」「圆法」「红队 A」 |
| 开题审核 | `research/notes/legendre-opening.md`（同 cache） |
| 旧 triage | `proofs/atom-hunt/legendre/LEGENDRE-TRIAGE.md`（其中把 central-gain 判为研究级，理由与本轮一致但未量化到“⇒ 父题”） |

## 附录 C：本轮交付物清单

```
proofs/atom-hunt/legendre-circle/
  REPORT.md                          <- 本文件
  lean/CirclePeripheralLoss.lean     <- main raw 快照（供本地复编译）
  lean/CentralGainHardness.lean      <- 硬度定理（241 行，EXIT=0）
  lean/StatementMatch.lean           <- 冻结陈述定义匹配（Iff.rfl，EXIT=0）
  lean/Axioms.lean                   <- #print axioms 复现
  build/                             <- 复编译好的 olean/ilean（11 MB）
  scripts/run_compile.sh             <- 手工 LEAN_PATH 编译 + RSS 采样
  scripts/{central_num,wscan,exact_large,scan,tri_check,rh_check}.py
  receipts/                          <- 编译日志（成功为空）
  data/task-central-gain.json, task-rh-central-zero-band.json,
       task-rh-upper-zero-band.json, scan_small.json, wn_ratio.npy
```

**一句话给 lead：** `circle-central-gain` 不是可攻的引理，而是**比父题更强的命题**；
本轮已把它形式化为 `central_gain + peripheral_loss ⇒ Legendre`（EXIT=0，仅标准 3 公理）。
要拿这 285 分，唯一的路是证明父题；不建议 claim。
