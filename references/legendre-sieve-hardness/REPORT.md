# REPORT — `sieve-port`：legendre 站 Richert/rough 筛法机器

日期：2026-12-05（Asia/Shanghai）· 执行：`sieve-port` · 状态：**第 1 轮：盘点 + 装配机器已编译，四条任务均未 claim（量化止损）**

冻结任务（本次抓取 2026-12-05 18:02，各 **361 分 / 0 claims**）：
`L-legendre-richert-weight-floor`、`L-legendre-richert-large-factor-cap`、
`L-legendre-richert-small-factor-cap`、`L-legendre-rough-two-almost-primes`。

---

## 0. 结论先行（决策级）

1. **四条任务不能按"移植筛库"处理**；本轮给出三条新的量化证据（其中两条机器验证）：
   - **(A) 参数退化**：三条 Richert 任务（floor + 两 cap）的参数是 `k₂ = log X/log y = 2`，恰是源论文 Campbell（arXiv:2603.10356v2）Prop 3.5 的 admissible 区间
     `0 < α < 1/2 − 1/k₂` 的**空集端点**（α<0）。论文 Theorem 1.1 实际用 `k₂ = 3.17`。冻结任务不是论文引理，是更硬的变体。
     （`rough-two` 无 k₂ 参数，但同样需要开放问题级的短区间素数下界，见 §4.3。）
   - **(B) 两条 cap 的真实值已逼近 cap**（精确整数计算，见 §4）：`C_small ≈ 0.30 n/log n`（cap 0.375，余量 1.27×），
     `C_large ≈ 0.81 n/log n`（cap 0.875，余量 1.08×）。而 1D 线性筛对短区间素数计数的最优常数是 **≈2–3×真值**（见 §4.2），
     差 2.5–3.2 倍。**cap 需要 2D 上界筛 / Iwaniec 型 switching，不是 1D 线性筛能及的。**
   - **(C) 四条任务合起来蕴含一个远超当前技术的定量 Legendre 定理**（本轮**已机器验证**，见 §3）：
     ```
     W n ≤ π((n², n²+2n]) + C_small n + C_large n
     ```
     故 floor（≥4/3）+ 两 cap（≤5/4）⇒ `π((n²,n²+2n]) ≥ n/(12 log n)` 对充分大 n 成立。
     这是每条窗口 ≥ 期望素数计数 1/12 ≈ 8.3% 的下界；BHP 只给出长度 `x^0.525` 的区间有素数，而本窗口长度 `2√x` 远小于 `x^0.525`。**该结论本身是开放问题级**。
2. **本轮唯一可交付的"机器"**：`lean/SievePortMachine.lean`（944 行，Mathlib only，EXIT=0/59 s/6.99 GB/公理标准三条），
   把 4 条冻结任务装配成上述定量 Legendre 定理，并逐字锁定 4 条冻结陈述（`rfl`）。
   **这不是任务证明**：4 条任务本身（floor + 2 caps + rough-two）仍未证。
3. **建议**：不 claim 四条中任何一条；若 desk 愿投入，唯一能过 cap 的路线是 **2D/区间上界筛（Iwaniec switching）**，
   估计 4–8k 行、有数学风险（与 `rough` 组 2026-12-04 `B-NEGATIVE` 的判决同源）。floor / rough-two 另需短区间素数密度（开放问题级）。
   详见 §5 的止损量化。

---

## 1. 盘点：仓库里到底有多少可复用的筛法机器

### 1.1 数据来源与口径

- `verified-imports.json`（2026-12-05 18:04 抓取，6708 个已验证模块）中匹配 `sieve|selberg|buchstab|rough|richert|almostprime` 的模块：**92 个**。
- 仓库本地 `.lean` 存在：**83/92**；这 92 个里本地已编译 `.olean` 的**只有 2 个**（`FareyInitialSieveLower`、`RoughFifthBridge`）。
- 表内另列了两个**本地未提交**的 2D 接口模块（`RoughFifthPair*`），它们不在 `verified-imports` 白名单，仅供设计参考。
  **⇒ 结论：verified-imports 白名单 ≠ 本地可 import。任何调用 92 个模块的证明都要先把依赖本地编译（单模块 45k 行量级，超 40 min/8 GB 预算）。**

### 1.2 可复用清单（三栏）

| 模块（已验证） | 体量 | 本地 | 可用接口 / 判定 |
|---|---|---|---|
| **`Mathlib.NumberTheory.SelbergSieve`** | Mathlib（已编译） | ✅ **直接可用** | `BoundingSieve`（任意 `support : Finset ℕ` + `ν`）、`SelbergSieve`、`siftedSum_le_mainSum_errSum_of_upperMoebius`、`upperMoebius_lambdaSquared`、`mainSum_lambdaSquared_eq_sum_mul_sum_sq`。**唯一的无条件、已编译的通用上界筛引擎。** |
| `Conjectures.Goldbach.RoughFifthMass` | 45,427 行 / 1.98 MB | 源码在，**未编译** | 无条件部分：`IsUpper/LowerRosserCertificate`、`siftedSum_le_mainSum_add_upperErrSum_upperRosser`、`mainSum_lowerRosserWeight_eq_setDensitySum`（一般组合筛 + Rosser 权）。**锐密度引擎 `exists_lower/upperRosserDensity...` 是条件定理**（假设 `Section13HatLayers` + `SuzukiClaim145SourceParameters`），不能无条件用。 |
| `Conjectures.Goldbach.CentralPrimeAlmostPrimeSeven` | 22,337 行 | 源码在，未编译 | `TH8000Amplitude.lower_at_four`（f(4)=0.9781）、`CentralUpperSieve.upper_at_two`（F(2)=e^γ）——**只有 s=2、s=4 两个点值**，没有全区间 F(s)/f(s)。 |
| `Conjectures.Goldbach.CentralSieveUpper` | 2,405 行 | 源码在，未编译 | 同上（s=2 上密度点值 + 一般上密度引擎的 s∈[3/2,4] 形式）。 |
| `Conjectures.Goldbach.SelbergSharpLargeSieve` | 1,382 行 | 源码在，未编译 | Selberg Λ² 大筛（频谱侧），与短区间素数计数无关。 |
| `Conjectures.Goldbach.RoughFifthBridge` | 5.5 KB | ✅ **已编译** | `minFac_pow_cardFactors_le`、`cardFactors_le_four`（本轮复用了同款论证）。 |
| `Conjectures.Goldbach.RoughFifthPairInterface`（**本地未提交**，不在白名单） | 4 KB | ✅ 已编译 | **条件接口**：`PairMassBound`、`PairDistribution`、`PairSiftedSumUpper`、`ThreeFactorAssembly` —— 即"二维 pair mass 上界"被显式列为假设。 |
| `Conjectures.Goldbach.RoughFifthPairSwitch`（**本地未提交**，不在白名单） | 18 KB | ✅ 已编译 | 2D switching 的**部分**代数（`primorial`、`prime_coprime_primorial`），未到 sieve 估计。 |
| `Conjectures.TwinPrimes.CofactorTwoLinearSieve` | 2,969 行 | 源码在，未编译 | **最接近 cap 的现成机器**：`cofactorSieve_siftedSum`、`cof_card_le_sifted`、`cof_rem_bound`、`cofactor_upper`（对 `#{s ∈ (Y,2Y] : s, rs−2 同时素}` 给 `C·Y/log²Y`）。这是"固定 r + 变 s"的 1D 线性筛实例，可小改后用于 `C_large` 的逐 q 上界。 |
| `Conjectures.TwinPrimes.FifthRootRoughPrimeMass` | ~700 行 | 源码在，未编译 | `twinBV_prefix_bound`（BV 型分布）、`twin_rosser_main`、`sifted_le_target` —— 带 BV 误差的 rough 质量上界。 |
| `Conjectures.TwinPrimes.MiddleNextFactorBuchstabDomain` | 40 行 | 源码在 | **只有陈述**（Buchstab 定义域），无 Buchstab 函数本身。 |
| `Conjectures.QuadraticPrimes.Sieve*`（14 个） | 2–4.7k 行 | 未编译 | 二次域专用 sieve（SwitchedCofactor 等），机制不同，不可直接移植。 |
| `Conjectures.Goldbach.FiniteRough*`（24 个） | 数十–4.3k 行 | 未编译 | 有限范围 wheel/rough 计数（`decide` 型），只覆盖小常数，不覆盖 n→∞。 |

**判定汇总**：
- **可直接复用**：`Mathlib.NumberTheory.SelbergSieve`（通用 `BoundingSieve`/Λ² 上筛），以及本轮自造的装配机器。
- **需小改**：`TwinPrimes.CofactorTwoLinearSieve`（改成"固定 q、变 r、区间 (n²/q,…]"的 1D 上界），`RoughFifthMass` 的 Rosser 证书部分（去掉 Suzuki 条件）。
- **缺**：**(i) 带锐 F(s)/f(s) 的无条件线性筛定理（区间支撑、显式误差）**；**(ii) 2D / Iwaniec switching 上界**；**(iii) Buchstab 函数 + 短区间素数密度**。

---

## 2. 最小机器清单（缺口 → 行数）

| 编号 | 机器 | 服务对象 | 现状 | 估计行数 |
|---|---|---|---|---|
| **M1** | 区间支撑的显式线性筛：对 `(A,A+h]`，`z = D^{1/3}`、误差 `Σ_{d≤D}|R_d| ≤ D`，给出 `π(I) ≤ h·V(z)F(s)+D`（及下界 `f(s)` 版） | 两 cap（逐 q，q 长区间段） | **缺**；`RoughFifthMass` 有 Rosser 证书但密度引擎带 Suzuki 条件；点值只有 F(2)、f(4) | 1.5–2.5k |
| **M2** | 2D 上界筛 / 区间 switching：把 `Σ_q π((n²/q,(n²+2n)/q])` 控到真值 1.1× 内 | 两 cap（大 q、短商区间） | **缺**；只能作为 `PairMassBound`/`PairSiftedSumUpper` 条件接口使用 | 2–4k，风险高 |
| **M3** | Buchstab 函数 ω(u)、基本引理误差、短区间素数密度 | floor、rough-two | **缺**（`MiddleNextFactorBuchstabDomain` 只有陈述） | 2–4k，数学上即开放问题 |
| **M4** | 装配 / 冻结陈述锁定 / 组合恒等式 | 全部 | **本轮已完成**（944 行，见 §3） | 0（已交付） |

**合计**：M1+M2 ≈ 3.5–6.5k 行（cap 路线）；M3 另计且是开放问题。与 `legendre-richert` 第 1 轮估计（4.2–7.9k）一致，本轮把缺口**定位到具体两个模块**（M1 可小改自 `CofactorTwoLinearSieve`；M2 只有条件接口）。

---

## 3. 本轮进展：装配机器（已编译、已核验）

### 3.1 文件

`lean/SievePortMachine.lean`（944 行，`import Mathlib` 单依赖，无 `sorry`）。
分阶段开发文件：`lean/SievePort.lean` + `SieveStage2..6.lean`（每个都单独 EXIT=0）。

### 3.2 机器内容（全部无条件、公理标准三条）

| 声明 | 内容 |
|---|---|
| `FrozenWeightFloor/SmallCap/LargeCap` + `frozen*_eq` | 三条冻结陈述**逐字**锁定，`= ... := rfl` |
| `weight_eq_list` | Richert 权按 `primeFactorsList` 的**带重数列表形式** |
| `log_eq_sum_factorization` | `log m = Σ_q v_q log q`（由 Mathlib 的 Finsupp 分解） |
| `big_factorization_le_one` | 窗口元素**至多一个**素因子 ≥ y，且重数为 1 |
| `weight_nonpos_of_three_le` | `Ω(m) ≥ 3 ⇒ w(m) ≤ 0`（用 `Ω − log m/log y ≥ 1` 的精细界，非平凡） |
| `weight_eq_one_of_prime` | 素数项权 = 1 |
| `weight_eq_pairWeight` | 半素数 `m = p·r`（p<y<r）的权 = `log p/log y` |
| `semiprime_structure` | `Ω=2` 粗元素的完整结构（`m = minFac·(m/minFac)`，两因子素、`minFac ≤ r`、`minFac<y<r`、`r ∈ cofactorPrimes`） |
| **`semiprime_sum_eq`** | `Σ_{Ω=2} w(m) = C_small n + C_large n`（用 `Finset.sum_bij` 建立 m ↔ (q,r) 双射） |
| **`W_le_primeWindow_add_C`** | **`W n ≤ π((n²,n²+2n]) + C_small n + C_large n`** |
| **`prime_density_of_program`** | floor + 两 cap ⇒ `π ≥ n/(12 log n)`（充分大 n） |
| **`legendre_of_program`** | 上述 ⇒ 每个充分大窗口 `(n²,n²+2n]` 含素数 |

### 3.3 编译回执

- `logs/RECEIPT-machine.txt`：`EXIT=0 ELAPSED=59s MAXRSS_KB=6,988,288`（≈ 6.99 GB，< 8 GB，< 40 min）。
- `logs/RECEIPT-stages.txt`：7 个阶段全部 `EXIT=0`，42–52 s，峰值 7.0–7.2 GB。
- `logs/RECEIPT-axioms.txt`：8 条主声明均 `[propext, Classical.choice, Quot.sound]`，**无 `sorryAx`**。
- 命令：`./run_compile.sh lean/SievePortMachine.lean SievePortMachine`（`--tstack=400000`）。

### 3.4 机器说明了什么（本轮最重要的定量事实）

`W_le_primeWindow_add_C` 是**机器验证的**。它把四条任务的角色钉死：
- floor 给 `W` 的下界（≥4/3）；
- 两 cap 给 `C_small + C_large` 的上界（≤ 7/8+3/8 = 5/4）；
- `Ω≥3` 项的负贡献被 `weight_nonpos_of_three_le` 丢掉；
- 于是净余 `4/3 − 5/4 = 1/12` **只能**来自窗口素数计数。

即：**这条 blue-sieve 程序本质上是一个"证明定量 Legendre"的程序**。因此四条任务不可能都是"标准筛法计算"；
至少要有一条携带开放问题级内容。这是本轮对 desk 的最重要反馈。

---

## 4. 两条 cap 的定量卡点（新增数值）

### 4.1 精确值（`data/caps.cpp`，精确整数筛 + 素数判定；`data/caps.txt`）

| n | `C_small/(n/log n)` | cap | 余量 | `C_large/(n/log n)` | cap | 余量 |
|---|---|---|---|---|---|---|
| 1e5 | 0.2994 | 0.375 | 1.25× | 0.7993 | 0.875 | 1.09× |
| 1e6 | 0.2945 | 0.375 | 1.27× | 0.8085 | 0.875 | 1.08× |

（与解析主项 `C_small ≈ 2ln(7/6) = 0.3084 n/log n`、`C_large ≈ 2ln(3/2) = 0.8109 n/log n` 一致。）

### 4.2 为什么 1D 线性筛不够

对 q 固定的商区间 `I_q = (n²/q, (n²+2n)/q]`，长度 `h_q = 2n/q`，高度 `A_q ≈ n²/q`：

- 真素数计数 ≈ `h_q / log A_q = h_q/((2−u)log n)`（`u = log q/log n`）。
- 显式线性筛（M1）：取 level `D = h_q^{1−ε}`、`z = D^{1/3}`（s=3，F(3)=2e^γ/3=1.202），
  主项 `= h_q·V(z)·F(3) ≈ h_q·(3e^{−γ}/log D)·1.202 ≈ 2.02 h_q/log h_q`，误差 `D = o(h_q/log h_q)`。
- 比值：`2.02·(2−u)·log n/log h_q`。`u = log q/log n`，`log h_q = log n − u log n + O(1)`。
  - small cap（`u∈[1/4,1/2]`）：`q≈n^{1/4}` 时比值 ≈ **3.0×**，`q≈√n` 时 `log h_q≈0.5log n`，比值 ≈ **6.0×**。
  - large cap（`u∈[1/2,1]`）：`q≈√n` 时 ≈ **6.0×**；`q→n` 时 `h_q→2`，线性筛退化为 trivial 界（每 q 最多 2 个整数），**比值发散**。
- 而 cap 只允许 **1.27× / 1.08×**。**⇒ 1D 路线在主体段差 3–6 倍，在短商区间段无有效上界，无解。**
- 唯一的已知补救是 **2D/区间 switching（Iwaniec 型）**，即 §2 的 M2；本仓库只有条件接口（`PairMassBound` 等），无证明。

### 4.3 floor / rough-two

- **floor**：`W = π + C_small + C_large + Σ_{Ω≥3}w`，其中 `Σ_{Ω≥3}w ≤ 0`（机器验证）。
  若窗口**没有素数**，则由两 cap 得 `W ≤ C_small + C_large ≤ 5/4 < 4/3`（数值上 `C_small+C_large ≈ 1.10 n/log n`），与 floor 矛盾。
  **⇒ floor + 两 cap 一起强迫窗口素数密度**，非初等（这已由 §3 的 `prime_density_of_program` 机器验证）。
  即使只用 1D 线性筛的极限（第 1 轮已算）也是 `S−Q ≈ 0.73 < 4/3`。
- **rough-two**：`#{Ω≤2, minFac⁴≥n}` 中素数占 `n/log n` 量级、半素数占 `1.1 n/log n` 量级；
  要证 `≥ c n/log n`（任意固定 c>0 且对所有 n≥1e15），要么证短区间（长度 `n^{3/4}` @ 高度 `n^{7/4}`）素数下界
  （BHP 只覆盖 `x^{0.525}=n^{0.919}`，不够），要么证 2D 半素数下界。**同属 M2/M3 缺口。**

---

## 5. 止损量化（逐任务）

| 任务 | 状态 | 已证到哪 | 缺哪条 | 差多少 | 剩余工作量 |
|---|---|---|---|---|---|
| `richert-weight-floor` | 未证 | 冻结陈述锁定；`W=π+C+Σ_{Ω≥3}w`；`Σ_{Ω≥3}w≤0`；`W≤π+C_small+C_large` | 窗口素数密度（M3）＋ floor 主项（`S` 下界 + `Q` 上界） | 1D 极限 `S−Q≈0.73 < 4/3`（差 45%）；且结论蕴含开放问题 | ≥5k 行，数学风险高 |
| `richert-small-factor-cap` | 未证 | 冻结陈述锁定；`C_small` 的定义与精确值；`C_small = Σ_q π(I_q)u_q` | M1（1D 逐 q 上界，3.0–3.5×真值）＋ M2（2D 到 1.1×） | 需 ≤1.27×真值；1D 只有 ~3× | 3.5–5k 行 |
| `richert-large-factor-cap` | 未证 | 同上；精确值 0.809 | M1（短商区间：`h_q∈[2,2√n]`）＋ M2 | 需 ≤1.08×真值；1D 只有 ~2–3× | 4–6k 行（短区间部分更硬） |
| `rough-two-almost-primes` | 未证 | 冻结陈述锁定；`Ω≤2` 半素数计数解析式 | M3（短区间素数下界 / 2D 半素数下界） | 需 `c n/log n`；半素数只有 `1.1n/log n` 但下界难；素数贡献需要 `n^{3/4}`@`n^{7/4}` 的素数下界 | ≥4k 行，开放问题级 |
| **装配（4→Legendre）** | ✅ **已证** | `W≤π+C_small+C_large`、`floor+caps ⇒ π≥n/(12log n)`、`⇒ Legendre` | — | — | 0（944 行已交付） |

---

## 6. 证据索引

- 机器：`lean/SievePortMachine.lean`（944 行，944=stages 合并）；`build/SievePortMachine.olean`、`.ilean`。
- 回执：`logs/RECEIPT-machine.txt`、`logs/RECEIPT-stages.txt`、`logs/RECEIPT-axioms.txt`；`build/SievePortMachine.log`。
- 盘点数据：`data/verified-imports.json`（6708 模块）、`data/caps.txt`、`data/caps.cpp`、`data/leg.html`。
- 上游情报：`../legendre-richert/REPORT.md`、`../legendre-richert/data/campbell.txt`（arXiv:2603.10356v2 §2–§4）、
  `../rough/B-NEGATIVE.md`（同一 2D 缺口的独立判决）。
- 编译脚本：`run_compile.sh`（`--tstack=400000`，监控 VmRSS）。

## 7. 下一轮计划（若继续）

1. **优先 M1**：以 `TwinPrimes.CofactorTwoLinearSieve`（2,969 行，含 `cof_rem_bound`/`cof_card_le_sifted`）为模板，
   做成"固定 q、区间 `(n²/q,(n²+2n)/q]`"的显式上界筛（目标 1.5–2.5k 行），先把 `C_small` 的**长商区间段**（`q ≤ n^{3/8}`）压到 2× 以内；
   再用 wheel/trivial 处理尾部，评估是否能拼出 cap。
2. **M2 只做接口**：沿用 `RoughFifthPairInterface` 的 `PairSiftedSumUpper`，把 cap 归约成"二维 pair mass 上界"命名假设，
   以便 desk 决定是否立正式项目。
3. 不碰 floor/rough-two 的素数下界（开放问题级），除非 M3 被单独立项。
