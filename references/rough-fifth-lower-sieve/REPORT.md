# REPORT — Ω=3 下界筛（`L-goldbach-red-team-a-rough-fifth-composite-mass`）

日期：2026-12-06（CST）· 角色：lower-sieve 子代理 · 模式：**只读仓库、本地写 Lean、未 claim/submit、未改仓库**
工作目录：`$WS/proofs/atom-hunt/lower-sieve/`（`$WS=/home/yanshiqwq/.dsh/storages/session-workspaces/20261130-101938-59fd`）

---

## 0. 结论先行

1. **冻结陈述未证，也没有 claim**。本轮交付的是：陈述的逐字拆解 + 两条**机器核验的归约**（绝对归一化 / 相对归一化）+ 一个**最小 Buchstab 原子步引擎**（含 Ω=3 专用形式）。
2. **正确的归约是"相对"形式**：总数 `|C|` 的任意正下界（常数可以极小）+ 四个互补类相对 `|C|` 的上界
   `α₁+α₂+α₄+α_nsf < 1`。**不需要**把总数下界做到真值的 89/100；按 F-归一化（`D·N/log²N`）写的版本会错误地要求 `b ≥ 1.1`（见 §2.2）。
3. **五个预算的量化状态**（详见 §5）：
   - `α₄`（Ω=4 类）：**已有** verified 模块 `Conjectures.Cuts.Task8d07…`：`C₄ ≤ (1/20)|C|`（真值 0.002，浪费 4.8 个百分点）；
   - `α_nsf`：可用初等平方除子计数做到任意小（真值 0.015–0.02，估 300–600 行）；
   - 总数下界（带 `D(N)`）：`RoughFifthMass` 已有无条件 `c·N/log²N ≤ |C|`，但 `c ≤ 2.1×10⁻⁹` 且**丢了 `D(N)`**；补 `localFactor` 的跟踪估 200–500 行，常数小无妨；
   - `α₁`（素数补数）与 `α₂`（半素数补数）：**相对上界缺失**，这正是 desk brief 的 "binary upper-bound sieve bounds P/K"。现有 `CentralSieveUpper` 只给**绝对**上界（显式常数 **K=4114**），不能当相对上界用；缺的是一台 **2D/切换相对上界筛**，估 6–10k 行（与先前 `B-FEASIBILITY` 的 5–8k 行一致）。
4. **可行性判断**：真值 `α₁+α₂+α₄+α_nsf ≈ 0.89–0.93`，只给 7–11 个百分点余量；`α₄` 已占 5 点。要在 10 天内补出 `α₁+α₂ ≤ 0.95−α_nsf−α₄` 的相对上界，难度是**"把上界筛做到 5–10% 精度"**，不是"差几百行"。**本轮不 claim；建议按 §7 的 go/no-go 继续。**

---

## 1. 冻结陈述拆解

### 1.1 逐字陈述（API 拉取，2026-12-06 03:16 CST，991 分，10 次 released、0 active claim）

```lean
let C := fun n : ℕ => (Finset.range n).filter (fun p =>
  Nat.Prime p ∧ n < 3*p ∧ 3*p < 2*n ∧ 1 < n-p ∧ n < (n-p).minFac^5)
let localFactor := fun n : ℕ =>
  ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ N₀, Even n →
  c*localFactor n*(n:ℝ)/(Real.log n)^2
    ≤ (((C n).filter (fun p => Squarefree (n-p) ∧
      ArithmeticFunction.cardFactors (n-p) = 3)).card:ℝ)
```

即：存在 `c>0`、`N₀≥4`，使每个充分大的偶数 `n` 都满足

```
c · D(n) · n/(log n)²  ≤  #{ p ∈ (n/3, 2n/3) :
      p 素数, n−p 平方自由, Ω(n−p)=3, minFac(n−p)^5 > n }
```

其中 `D(n)=∏_{p|n, p>2} (p−1)/(p−2) = ∏_{p|n,p>2} (1+1/(p−2))` 是 Goldbach 型局部修正因子（可为 1，也可 ~e^γ log log n）。

**等价写法**：`n = p + q₁q₂q₃`，`p,qᵢ` 素数，`p,q₁q₂q₃ ∈ (n/3,2n/3)`，`qᵢ > n^{1/5}`，且 `q₁q₂q₃` 平方自由。这是"素数 + 三素因子几乎素数"的定量下界（Wang/Chen 型 `1+3` 的计数强化版，带第五根粗糙性与平方自由限制）。

### 1.2 机器已验证的硬事实

- 所有 `m=N−p`（`p∈C`）满足 `minFac(m)^5 > N`，故 `Ω(m) ≤ 4`（`Conjectures.Goldbach.RoughFifthBridge_aux.cardFactors_le_four`，已 verified，本轮重新编译通过）。
- `Ω(m)=1 ⟺ m 素数`；`Ω(m)≥1`。因此候选集按 `(平方自由?，Ω)` 精确分成
  `K₁ ⊔ K₂ ⊔ K₃ ⊔ K₄ ⊔ K_nsf`，其中 `K_k = {p∈C : Squarefree(N−p) ∧ Ω(N−p)=k}`。本轮 `LowerSieveSkeleton.K3_lower_bound` 机器核验了
  `|C| ≤ |K₁|+|K₂|+|K₃|+|K₄|+|K_nsf|`（即目标类 ≥ 总数 − 其余四类）。
- 目标类 = `K₃`。

### 1.3 数值规模（本轮自写精确枚举，`num.py`，筛到 4×10⁶）

记 `F(N)=D(N)·N/(log N)²`。

| N | \|C\| | D | \|C\|/F | K₁/|C| | K₂/|C| | K₃sf/|C| | K₄sf/|C| | nsf/|C| | (K₁+K₂+K₄+nsf)/\|C\| |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 10⁴ | 195 | 1.333 | 1.24 | .349 | .538 | .0615 | .000 | .051 | .938 |
| 10⁵ | 1,285 | 1.333 | 1.28 | .400 | .470 | .1027 | .0023 | .025 | .897 |
| 10⁶ | 8,737 | 1.333 | 1.25 | .388 | .489 | .1071 | .0018 | .0144 | .893 |
| 2×10⁶ | 15,568 | 1.333 | 1.23 | .393 | .487 | .1055 | .0017 | .0123 | .894 |
| 510510 | 13,700 | 4.137 | 1.12 | .440 | .478 | .0715 | .0002 | .0107 | .929 |
| 2×3×10⁶ | 42,874 | 2.667 | 1.19 | .409 | .486 | .0952 | .0008 | .0085 | .905 |

（完整跑数见 `num.py`；注意 triage 报告里的 `K3sf/|C|=0.32–0.42` 与本轮实测 0.06–0.11 不一致，原因已定位：`rough_mass.py` 里 `if m < spf[m]**5: continue` 保留的是 `minFac^5 ≤ m`（非粗糙），与冻结的 `minFac^5 > n` 相反；本表用修正后的枚举，且 `|C|` 与 `PROBLEM.md` 的已知表（N=10⁵/10⁶ 为 1,285 / 8,737）逐值吻合。）

**关键量**：真值 `α₁+α₂+α₄+α_nsf ∈ [0.89,0.93]`，只留 7–11 个百分点。

---

## 2. 它要的"Ω=3 下界筛"是什么

### 2.1 三条路线

| 路线 | 形式 | 需要 |
|---|---|---|
| A 互补分解（本轮机器核验） | `|K₃| ≥ |C| − |K₁|−|K₂|−|K₄|−|K_nsf|` | 总数正下界 + 四个互补类上界 |
| B 直接切换（desk brief 建议） | 固定两个较小素因子 `u,v`，数 `p` 与 `w=(n−p)/(uv)` 同时为素数 | 2D 下界筛 + switching（parity 障碍） |
| C 桥恒等式 | `2C′ = |C| − Σλ − 2C₃`（`RoughFifthBridge`） | 需要 `C′`（素数补数）的上界与 `Σλ` 的小上界；`Σλ` 是符号和，同样难 |

路线 A 是唯一能在现有 verified 资产上"拆成可命名缺口"的；本轮 skeleton 即路线 A。

### 2.2 路线 A 的两种归一化（**这是本轮最重要的纠正**）

- **F-归一化**（我最初写的）：要求 `b·F ≤ |C|`、`K_i ≤ a_i·F` 且 `b > Σa_i`。由于 `K_i ≥` 真值，`Σa_i ≥ 1.11F`，故必须有 `b > 1.11`，即总数下界至少是 `|C|` 真值的 **89%**。
- **相对归一化**（正确）：要求 `K_i ≤ α_i·|C|` 且 `Σα_i < 1`，再加**任意** `b>0` 的 `b·F ≤ |C|`。此时 `|K₃| ≥ (1−Σα)|C| ≥ (1−Σα)b·F`，`c=(1−Σα)b>0`。**b 可以极小**（现有 2.1×10⁻⁹ 也行）。

两条归约都在 `LowerSieveSkeleton.lean` 里机器核验（`composite_mass_of_budgets` / `composite_mass_of_rel_budgets`），结论类型与 frozen 陈述逐字 defeq（`Check3.lean` 用 API 原文当 `example` 类型通过）。**desk brief 的 "P/K 一致有界" 对应的正是相对形式。**

---

## 3. 盘点：verified-imports / 本仓可复用件

`verified-imports` 快照 6,730 模块（`proofs/atom-hunt/pool-triage/verified-imports-movan.json`），名字含 `sieve` 53 个、含 Buchstab/Rosser/Selberg/Switch/Cofactor 等共 73 个。与本任务相关的：

| 模块 | 行数 | verified? | 本地 olean? | 作用 / 与 Ω=3 下界的关系 |
|---|---:|---|---|---|
| `Conjectures.Goldbach.RoughFifthMass` | 45,427 | ✅ | ❌（未编） | **唯一无条件总下界** `∃c>0, c·N ≤ |C|·log²N`；用 Suzuki/Rosser 下筛 + BV + Mertens。常数 `c = k·b/4`，`b=exp(−D)`，`D ≥ mertensSecondConstant + 10ζ(2) ≥ 16.7` ⇒ `b ≤ 5.5×10⁻⁸`，`k = suzukiContinuousLowerFactor(11/5)/2 ≈ 0.148` ⇒ **`c ≤ 2.1×10⁻⁹`**；且 `sieveDensity_invlog_lower` 只证 `b/log N ≤ sieveDensity`，**丢了 D(N)** |
| `Conjectures.Goldbach.RoughFifthBridge` | 110 | ✅ | ✅ | `2C′ = |C|−Σλ−2C₃` 精确恒等式；`Ω≤4`（`cardFactors_le_four`）。本 skeleton 直接 import |
| `Conjectures.Goldbach.RoughFifthSquareError` | 87 | ✅ | ❌ | `z·#nsf ≤ N`（`z^5≤N`）⇒ `#nsf ≤ N^{4/5}`；对 `F=N/log²N` 只给 `N^{-1/5}F`，**渐近可忽略**，可作 `α_nsf→0` 的原料 |
| `Conjectures.Goldbach.CentralSieveUpper` | 2,405 | ✅ | ✅（本轮编，6 min） | **绝对**上界：`C(n)=Σ_{prime pairs} log p log(n−p) ≤ K·n·S(n)`，源码里 `refine ⟨4114, …⟩`，即 **K=4114**（不是相对上界；`S(n)=localFactor n`）。换算到 F-归一化约 `1.6×10⁴·F`，比需要的 1.2 大 4 个数量级 |
| `Conjectures.Cuts.Task8d07a28158b09287eb165feb` | 1,673 | ✅ | ❌（依赖 RoughFifthMass/Taske724） | **Ω=4 上界（相对！）**：`|{p∈C: Ω(N−p)=4}| ≤ (1/20)|C|`。这是 `α₄` 的直接来源（真值 0.002，白耗 4.8 个百分点余量） |
| `Conjectures.Cuts.Taske724d7d203de1af512de02c5` | 18,453 | ✅ | ❌ | Task8d07 的 Chen switching/上 Rosser 机器 |
| `Conjectures.TwinPrimes.CofactorTwoLinearSieve` | 2,969 | ✅ | 仅 `proofs/atom-hunt/sieve-port/build/` 有旧 olean | 任意 `BoundingSieve` 的 Selberg 最优**上**筛（`SelbergOptimal`），非 Ω=3 下界 |
| `Conjectures.Goldbach.ChenG3SwitchedUpper` | 9,906 | ✅ | ❌ | 名字像"G3"，实为重大弧/特征和估计（Chen 的另一条腿），不含 Ω=3 下界 |
| Mathlib `Mathlib.NumberTheory.SelbergSieve` | 406 | ✅（Mathlib） | ✅ | `BoundingSieve`/`SelbergSieve` 通用上界定理；无下界 |
| `Conjectures.Goldbach.RoughFifthParityBudget` | 192 | ❌ | ✅ | 本地 scratch：桥恒等式 + `partition_bound`（`C′+C₂+C₃+C₄ ≥ |C|`）；不可提交 |
| `Conjectures.Goldbach.RoughFifthPairSwitch` / `PairInterface` | 414+79 | ❌ | ✅ | 上轮 M0：半素数层的 box/两层卷积接口；不可提交 |
| `Conjectures.Goldbach.PrimePlusFourFactors` | 363 | ❌ | ❌ | 本地研究件：无条件 `∃p, Ω(N−p)≤4 ∧ Squarefree`（存在性，非计数） |
| `Migrated/subfish-zhou/.../wu2008/…/Omega3Switching.lean` 等 | 61–120/文件 | ❌ | ❌ | Wu04/Wu08 双筛的 Ω=3 switching（**不同项目**：1+1.8938）；不在 Main/白名单，不能 import，只能读 |

**结论**：下界侧现有的是 **1D 总下界**（RoughFifthMass）与 **1D/2D 上界**（Selberg/CofactorTwo/CentralSieveUpper/Task8d07）。**没有任何模块给出 `K₃` 的下界，也没有相对 `K₁/K₂` 的上界**。`Migrated` 的 Ω3 switching 是另一个问题的机器，移植成本 >5k 行。

---

## 4. 交付物：skeleton 设计与回执

### 4.1 `LowerSieveSkeleton.lean`（348 行，`import Mathlib` + `RoughFifthBridge`）

内容：
- frozen 对象逐字定义（`Cand`、`localFactor`、`Ksf`、`Knsf`、`target`、`scale`）；
- `mem_Cand` / `cardFactors_le_four` / `one_le_cardFactors` 等基础引理；`Ksf_one_eq`（`K₁` 恰为素数补数集）；
- `Cand_subset_union`（五类分解）与 `K3_lower_bound`（`|C| ≤ K₁+K₂+K₃+K₄+K_nsf`）；
- 两条归约：
  - `Budgets` + `composite_mass_of_budgets`（F-归一化；保留作"锐度"分析）；
  - `RelBudgets` + `composite_mass_of_rel_budgets`（相对归一化；主归约）；
- `one_le_localFactor`、`scale_nonneg`、数值 side-condition 示例。
- **与 frozen 陈述逐字 defeq**：`Check3.lean` 以 API 原文为 `example` 类型，`exact composite_mass_of_rel_budgets hT hR` 通过。

### 4.2 `BuchstabStep.lean`（302 行，`import Mathlib`，自包含）

最小 Buchstab 引擎（squarefree 集合）：
- `Rough z a`、`roughCount A z`、`omegaRoughCount A k z`；
- `roughCount_succ_eq`：`S(A,z) = S(A,z+1) + #{a∈A : Rough z a ∧ (z+1)∣a}`；
- `roughCount_succ_eq_div`：`S(A,z) = S(A,z+1) + S(A/(z+1), z)`（除法双射）；
- `omegaRoughCount_succ_eq_div`（`k≥1`）：`S_k(A,z) = S_k(A,z+1) + S_{k−1}(A/(z+1), z)`；
- **Ω=3 专用**：`omega3_buchstab_step`：`S₃(A,z) = S₃(A,z+1) + S₂(A/(z+1), z)`。

这是 Rosser–Iwaniec/Buchstab 下界筛的**原子步**（逐素数一次、无解析输入）。把它的迭代与 `S₂` 的相对上界组合，就是 §5 中 `α₂` 所需的机器；**迭代本身未做**（多日工作量）。

### 4.3 编译回执（本机，`--tstack=400000`，均 <8 GB、<40 min）

| 文件 | 行 | EXIT | 时间 | 峰值 RSS | 公理 | sorry |
|---|---:|---:|---:|---:|---|---|
| `LowerSieveSkeleton.lean` | 348 | 0 | 45.0 s | 6.95 GB | `propext, Classical.choice, Quot.sound` | 无 |
| `BuchstabStep.lean` | 302 | 0 | 42.5 s | 6.89 GB | 同上（三条主定理） | 无 |
| `Check3.lean`（frozen 逐字 + axioms） | 23 | 0 | 41.8 s | ~6.9 GB | — | — |
| `Conjectures.Goldbach.CentralSieveUpper`（仓库源码，本轮自编） | 2,405 | 0 | ~6 min | ~7 GB（估计） | 标准三条（既有 verified） | 无 |

SHA256：`LowerSieveSkeleton.lean` = `37e759782a068b6d1766f17264b46dc3f77d82ee2e07697ab197fc536160528c`，`BuchstabStep.lean` = `e61e95c37fa1dcb7935e03fa532b68ba2a29a6a5c2ab459ebe1d8663411b479f`。构建脚本：`build/leanpath.txt` + raw `lean`（`lake env` 会拒绝根目录外源文件）。

### 4.4 环境事实（供接手）

- 仓库未改：所有新文件都在 `proofs/atom-hunt/lower-sieve/`，`goldbach-proofs/` 只读。
- 编译方式（`lake env lean` 不接受根目录外文件）：
  ```sh
  LP=$(cd $WS/goldbach-proofs/lean && /usr/local/lean4-v4.36.0/bin/lake env printenv LEAN_PATH)
  LEAN_PATH="$LP" /usr/local/lean4-v4.36.0/bin/lean --tstack=400000 \
    -o build/LowerSieveSkeleton.olean -i build/LowerSieveSkeleton.ilean LowerSieveSkeleton.lean
  # import 自己/额外模块时 LEAN_PATH="$LP:build"（build 必须放后面，否则会遮蔽仓库内 Conjectures.*）
  ```
- 未编、但 verified 的模块（提交可用，本地要用得先花 1.5–3 h 编 `RoughFifthMass`/`Taske724`/`Task8d07`）：`RoughFifthMass`、`RoughFifthSquareError`、`Task8d07…`、`CofactorTwoLinearSieve`。本轮只对 `CentralSieveUpper` 做了本地源码编译。

---

## 5. 任务的缺口量化（五个预算）

记 `F(N)=D(N)·N/(log N)²`，真值见 §1.3。

| # | 预算 | 真值 | 需要的常数 | 现有 | 量化缺口 / 估行数 |
|---|---|---|---|---|---|
| T | `b·F ≤ |C|`（带 D） | `|C|≈1.2F` | 任意 `b>0` | `RoughFifthMass`: `c·N/log²N ≤ |C|`，`c≤2.1×10⁻⁹`，**无 D** | 补 `localFactor` 跟踪：`sieveDensity = (1/log N)·∏_{q|N}(1−1/(q−1))⁻¹·(1+o(1))`，需把 `sieveDensity_invlog_lower` 从 `b/log N` 改成 `b·localFactor N/log N`；**200–500 行**，不需锐常数；然后 `c = k·b/4·(1−Σα)` 任意小 |
| 1 | `K₁ ≤ α₁|C|` | 0.38–0.44 | `α₁ ≲ 0.45` | **无相对上界**。`CentralSieveUpper` 绝对上界显式 `K=4114` ⇒ F-归一化 ~`1.6×10⁴·F` | 相对化需要 `|C| ≥ b'F` 且 `b'` 不太小（现有 `b'=2×10⁻⁹`，直接用会放大 10⁹ 倍）⇒ 必须**另做相对上界**。1D 上筛 + 去掉 `p` 素性（只数 `m=N−p` 粗糙）或 2D 上筛；估 **2–4k 行** |
| 2 | `K₂ ≤ α₂|C|` | 0.47–0.49 | `α₂ ≲ 0.48` | **无**（`CofactorTwoLinearSieve` 是任意权重的 Selberg 上界接口，但没有这个候选集的相对实例） | 这是 **2D（半素数）相对上界**，也就是 desk 一直缺的那台；`B-FEASIBILITY` 实测二层质量常数 0.29 vs 预算 0.1115，差 1.4×；估 **4–8k 行** |
| 4 | `K₄ ≤ α₄|C|` | 0.0006–0.002 | 任意 `α₄<...` | **`Task8d07…`（verified）给 1/20 = 0.05** | 已可用（但 0.05 白耗 4.8 个百分点，建议后续把 1/20 压到 1/100 量级，估 +500 行） |
| nsf | `K_nsf ≤ α_nsf|C|` | 0.008–0.05 | 任意小 | `RoughFifthSquareError` 给 `N^{4/5}`（= `N^{−1/5}F`，可忽略但太粗） | 初等计数 `Σ_{q>N^{1/5}} #{p∈C : q²|N−p}`，`≤ N^{4/5}/log²N` ⇒ 对任意 `ε>0`、`N≥ε^{−5}` 有 `nsf ≤ ε|C|`；估 **300–600 行** |

**关键代数**：`α₁+α₂+α₄+α_nsf < 1`。若 `α₄=0.05`、`α_nsf=0.01`，则 `α₁+α₂ < 0.94`；真值 0.86–0.93，余量只有 **1–8 个百分点**。即使 `Task8d07` 的 1/20 压到 0.01，`α₁+α₂` 也必须在 **0.94** 以内 —— 这就是"相对上筛要做到 5–8% 精度"。

**关于 sifting limit（为什么不能"把 1D 下筛加大"）**：`s = log D/log z = (1/2)/(1/5) = 2.5`。1D 下筛 `f₁(2.5)=2e^γ log(1.5)/2.5 ≈ 0.289>0`（所以总候选集能下界）；但要把 `Ω=3` 从 `Ω≤4` 里分出来，最近的 2D 类比需要 `f₂(2.5)`，而 `κ=2` 的 sifting limit `β₂=4.266`（D–H），`f₂(u)=0 (u<β₂)`。即**标准 2D 下筛在 `s=2.5` 处输出零**；必须用 switching/交换权重（Chen 型），这正是缺的那台。这一条与 `proofs/buchstab-infra/PROJECT-CONCLUSION.md` 的三条独立量化一致。

---

## 6. 关于"能不能在 10 天内做成"的量化判断

- **纯工程量**（T + nsf + 复用 α₄）≈ 1–1.5k 行 + 2–3 h 的重编译，可行。
- **真正的门槛**是 `α₁+α₂`：
  - 若只要求"存在上界"，Selberg 给 ~2–3× 真值（`α₁+α₂ ≈ 2.2–3`），远超 1；
  - 要做到 `<0.94`，相对误差必须 **<8%**；现有最好的切换机器（`B-FEASIBILITY`）在 Ω=3 上界任务里给 `0.21 vs 真值 0.106`（≈2×），在 Ω=2 层给 `0.29 vs 预算 0.11`（2.6×）。**缺口因子 ≈2–3，不是常数优化能补的**。
- **替代的直接路线**（固定 `u,v` 数 `p,w` 双素数）会撞 parity：`p + uv w = n` 的二元下界筛在 `s≤2.5` 同样被 sifting limit 挡住（`β₂=4.266`），除非用 Chen switching 把其中一个变量降为 `P₂` —— 那就回到 `α₂` 的同一台机器。
- **结论**：10 天内做出 `K3_lower` 的概率不高；但**并非"研究级/太难"四个字**：具体缺的是"相对 `K₁/K₂` 上界（2D 上筛 + switching），常数精度 5–8%"这一台，估 6–10k 行。若 lead 愿意投，建议按 §7 的里程碑，第 5 天用 `α₁+α₂` 的实测常数做 go/no-go。

---

## 7. 建议的 10 天接手计划（go/no-go）

| 天 | 目标 | 验收 / 止损 |
|---|---|---|
| 1–2 | 编 `RoughFifthMass`；补 `sieveDensity ≥ b·localFactor/log N`（T） | `∃b>0, b·localFactor N·N/log²N ≤ |C|` 编译、无 sorry |
| 3 | 补 `nsf`（300–600 行）；import `Task8d07` 拿 α₄ | `K_nsf ≤ ε|C|`（任意 ε）编译 |
| 4–5 | 相对 `K₁` 上界：1D 上筛 + 去掉 `p` 素性/切换试点，测常数 | **day-5 gate：若 α₁ 的实测上界 >0.45 或 α₂ 试点 >0.49，停止**（余量不够） |
| 6–10 | 2D 相对 `K₂` 上界（Selberg/RI switching，4–8k 行） | α₁+α₂+α₄+α_nsf < 1 的整链编译；否则按 §5 交量化报告 |

**不建议**：直接 claim 后硬做；π 的绝对值上界路线（`CentralSieveUpper` 的 4114 常数即使优化到 3.5 仍是 F-归一化，不能变成相对上界）。

---

## 8. 复现与文件

```
proofs/atom-hunt/lower-sieve/
├── LowerSieveSkeleton.lean      # 329 行，归约（绝对+相对），EXIT=0
├── BuchstabStep.lean            # 302 行，Buchstab 原子步 + Ω=3 形式，EXIT=0
├── Check.lean / Check2.lean / Check3.lean   # axioms + frozen 逐字类型检查，EXIT=0
├── num.py                       # 精确枚举（SPF 到 4e6；修正 triage 的粗糙条件）
├── build/                       # olean/ilean/日志/leanpath.txt（非仓库）
└── REPORT.md                    # 本文件
```

- API 原文：`curl -sSL "https://www.movan.tech/goldbach/api/task?lemma=L-goldbach-red-team-a-rough-fifth-composite-mass"`（2026-12-06 03:16 CST，991 分）。
- 数值复现：`python3 num.py`（约 5 s，输出 §1.3 表）。
- 未 claim、未 submit、未改仓库；`goldbach-proofs/` 下只新增了本轮自编的 `CentralSieveUpper.olean`（在 `lower-sieve/build/`，不在仓库内）。

---

## 9. 诚实标注

- 冻结陈述**没有证明**；本报告不声称任何接近完成的东西。
- §1.3 的数值是**真值**枚举（不是证明）；§5 的"真值"列来自该枚举。
- `Task8d07` 的 `1/20` 是从源码 theorem 语句读出的（verified 模块，本地未编译）；`CentralSieveUpper` 的 `K=4114` 同理（本轮已本地编译，但常数是读源码 `refine ⟨4114,…⟩`）。
- Buchstab 原子步只证了**一步**；迭代、`σ₂` 渐近、level of distribution 全都没做。
