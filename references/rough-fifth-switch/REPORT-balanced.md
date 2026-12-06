# REPORT-balanced — `L-goldbach-blue-rough-fifth-balanced-product-switch` (173 分)

作者：子代理 `switch-balanced`　时间：2026-12-06 15:12 (+08:00)
结论一句话：**冻结陈述为真（数值验证到 N=10⁸，趋势稳定），但用本地已核验资产证不出来**；
这是 route `rough-fifth-parity` 里「高乘积两盒取 6/5 系数」的承重腿，需要的正是参考论文
(Bordignon–Johnston–Starichkova, arXiv:2207.09452v6, Theorem 6/Theorem 51) 那一类
**一维线性筛上界**的**极限常数**，而论文本人在同类盒上用的是 ≥8 的乘数（见任务 brief）。
本轮交付：一份编译通过（EXIT=0，公理仅 `[propext, Classical.choice, Quot.sound]`）的
**归约文件**，把「冻结陈述 ⇐ 锐筛上界」这一步机器化，并把缺口量化到常数级。

未 claim / 未 submit / 未改任何受跟踪文件。

---

## 0. 判决与分层

| 层次 | 内容 | 状态 |
|---|---|---|
| L0 | 冻结陈述逐字可解析，定义（`C₂`、`D`、`B`、`C`）与题面一致 | ✅ 机器验证 |
| L1 | 每个求和项 ≤ 1 ⇒ `switchSum ≤ #B` | ✅ 机器验证 |
| L2 | `switchSum = #primeTriples − modelSum`（精确分解） | ✅ 机器验证 |
| L3 | 素数残余 ⇒ 与 primorial 互素 ⇒ `#primeTriples ≤ #siftedTriples` | ✅ 机器验证 |
| L4 | 残余可逆（`minFac(N−uvw)=u`、`minFac(vw)=v`）⇒ 不同三元组给不同 p ⇒ `#primeTriples ≤ |C|` | ✅ 机器验证 |
| L5 | **锐筛上界**：`#siftedTriples ≤ modelSum + ε|C|` | ❌ 缺（本报告的核心） |
| L6 | L5 ⇒ 冻结陈述 | ✅ 机器验证（`frozen_of_sieve_bound`） |

L5 就是参考论文里那一类上界筛；仓库里**存在**其通用引擎（`RoughFifthMass` 的
Rosser 上界筛 + BV，见 §4），但（a）`RoughFifthMass.olean` 当前**未构建**（§5.2），
（b）本盒还缺三因子集的 BV 输入与盒质量评估（§6），（c）**最关键**：按现有 BV 水平
（`D = N^{1/2}`）配 `z = N^{1/5}`，筛常数最好只到 `F(2.5) = 1.42`，仍然超界 1.19×（§2）。

---

## 1. 数值真相（精确枚举，逐候选集扫全）

`C₂ = 0.6601618197`，`D` 按题面定义逐 m 精确求。`S1 = #{i∈B : N−uvw 是素数}`，
`S2 = Σ_B (6/5)·2·C₂·D(aN)/log p`（冻结求和里的模型项），`sum = S1 − S2`（即冻结左端）。

| N | \|B\| | S1 | S2 | sum | \|C\| | S2/S1 | \|B\|/\|C\| | sum/\|C\| |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 10⁴ | 16 | 2 | 4.7 | −2.7 | 195 | 2.35 | 0.082 | −0.0139 |
| 10⁵ | 148 | 19 | 31.5 | −12.5 | 1 285 | 1.66 | 0.115 | −0.0097 |
| 10⁶ | 1 572 | 216 | 263.9 | −47.9 | 8 737 | 1.22 | 0.180 | −0.0055 |
| 10⁷ | 19 892 | 2 347 | 2 788.8 | −441.8 | 62 748 | **1.19** | 0.317 | −0.0070 |
| 10⁸ | 195 214 | 19 544 | 23 563.6 | −4 019.6 | 495 835 | **1.21** | 0.394 | −0.0081 |

（`|C|` 一列曾因 `np.int64` 在 `minFac^5` 上溢出而偏小，已改用 Python 整数重算；
表中 10⁶、10⁷ 的 `|C|` 为修正值 8 737 / 62 748，旧值 7 017 / 50 418 作废。
脚本：`num/balanced_switch_numerics.py`，`C3bal` 列在 10⁴–10⁷ 与 `S1` 逐点相等。）

三点结论：

1. **冻结不等式为真**，且 `sum < 0` 稳定成立（模型系统性超出真值 19%–22%，N≥10⁶ 时
   稳定在 1.19–1.22），因此对任意 ε>0 都成立；但余量只有 `|sum| ≈ 0.6%–1.4%·|C|`。
2. **平凡路线必败**：`sum ≤ |B|`，而 `|B|/|C|` 实测单调上升：
   0.082(10⁴) → 0.115(10⁵) → 0.180(10⁶) → 0.317(10⁷) → 0.394(10⁸)
   （`|B| ~ N·polylog/log N`、`|C| ≈ 1.65·N/log²N`）。于是 `sum ≤ |B| = 0.39|C|`（10⁸），
   对 `ε < 0.39` 的任意 ε 都已失败，且该比值仍在上升；
   要证 `sum ≤ ε|C|` 必须拿到 **约 84% 的抵消**（`S1/S2 ≈ 0.83`，即锐到 16%）。任何 >16%
   损失的估计都会失败；相对边界 6/5 的余量只有 `1.19/1.2 = 0.8%`（10⁸ 时 `1.21/1.2`
   方向对但余量 <1%）。
3. **`S1 = C₃ᵇᵃˡ` 逐点相等**（10⁴: 2=2，10⁵: 19=19，10⁶: 216=216，10⁷: 2347=2347；
   10⁸ 未算该列）：`S1` 恰是中央候选集里
   「补数 = 三个 >N^{1/4} 的素数之积」的子盒计数。机器侧只证了 `≤`（§3 L4），但等式表明
   本任务 = **balanced Ω=3 子盒的局部模型上界**，与父题 `T₃ ≤ 3M/10` 的语言一致。

---

## 2. 冻结陈述到底要求什么常数

记模型 `S2 = (6/5)·Σ_B 2C₂D(aN)/log p`，真值 `S1`，则要求 `S1 ≤ S2 ⇔ 乘数 6/5`。

- 真实乘数：`S2/S1 = 1.19–1.22`（10⁶–10⁸），即**理想乘数 ≈ 1.0**（模型本身已比真值高
  19%–22%，其中 6/5 的 20% 大部分被 `D(aN)`（用 `(q−1)/(q−2)`）与正确奇异级数
  （`q/(q−1)`）之间的差吃掉）。
- 参考论文（同类 Ω=3 盒，B 为三素数积集）给出的是
  `S(B,P(y)) < |B|·V(y)·[2e^γ/(1/2−α₃) + εC₁(ε)e²h]`，
  配合 `V(y) < 3U_N/log N` 的三倍因子，就是任务 brief 写的「传统上筛在同一盒的乘数**至少为 8**」。
- `6/5` 与线性筛常数的关系（本报告的一个定位结论）：
  一维线性筛上界 `F(s) = 2e^γ/s`（`1 ≤ s ≤ 3`，`s = log D/log z`）。
  `F(3) = 2e^γ/3 = 1.18738 ≤ 6/5 = 1.2`，而 `F(2.5) = 1.4249`、`F(2) = 1.7811`。
  **若把 6/5 按"筛乘数"口径理解，它只在筛水平取到极限 s=3 时才成立**
  （`F(3)` 恰好低于 1.2 约 1%，这个数值吻合过于整齐，不太可能是巧合）。
- 本地能拿到的水平：`RoughFifthMass:43576 roughFifthBVSubHalf (σ<1/2)` 给 `D ≈ N^{1/2−σ}`，
  `z = N^{1/5}`（`C` 的第五根粗糙度）⇒ `s ≈ 2.5` ⇒ `F = 1.42`，**超界 1.19×**。
  要 `s=3` 需要 `D = z³ = N^{3/5}` 的分布水平，超出已知 BV（`N^{1/2}`）；
  只能靠 brief 里写的**三线性平均 / switching**，而论文在该盒并没有给出 6/5
  ——这是 desk 提出的**加强版**：brief 记原论文乘数 ≥8，冻结要求 1.2，要改进 6.7×。

⇒ 本任务不是装配题，而是一条**未发表的研究级加强**。

---

## 3. 已交付的机器可验证部分

文件：`proofs/atom-hunt/switch/BlueRoughFifthBalancedProductSwitch.reduction.lean`
（**故意不放在** `BlueRoughFifthBalancedProductSwitch.lean`，且**故意不声明**
`Conjectures.Goldbach.BlueRoughFifthBalancedProductSwitch`，防止被误当作证明提交。）

内容（全部 EXIT=0、无 `sorry`/`axiom`/`native_decide`）：

| 声明 | 形态 |
|---|---|
| `C₂_nonneg : 0 ≤ C₂` | tprod 非负 |
| `D_nonneg : 0 ≤ D m` | 逐因子非负 |
| `mem_box` | 盒内三元组的全部 11 条约束展开 |
| `resid_window` | `N < 3·(N−aw)`、`3·(N−aw) < 2N` |
| `switchTerm_le_one` / `switchSum_le_box_card` | 每项 ≤ 1 ⇒ `switchSum ≤ #B` |
| `sum_ite_prime`, `switchSum_eq` | `switchSum = Σ 1_{p prime} − modelSum` |
| `primeTriples_le_sifted` | 素数残余与 primorial 互素（本盒 `z ≤ N/3`） |
| `minFac_mul_prime`, `minFac_triple`, `minFac_aw` | `minFac(u(vw)) = u`、`minFac(vw) = v` |
| `primeTriples_mem_cands`, `primeTriples_inj`, `primeTriples_card_le_cands` | `#primeTriples ≤ |C|` |
| **`frozenStatement_iff`** | `FrozenStatement ↔ FrozenStatementVerbatim`（题面**逐字**版，含 `let` 绑定与原式 `3*a*w` 的括号形状） |
| **`frozen_of_sieve_bound`** | `(∀ε>0, 最终 #siftedTriples ≤ modelSum + ε|C|) ⇒ FrozenStatement` |

文件共 **431 行**。即：**唯一未证输入被压缩成一条上界筛陈述**，其余（含 `minFac` 可逆性、
互素性、注入、以及「具名定义版 = 冻结题面逐字版」）全部机器化。因此
`frozen_of_sieve_bound` 直接作用在冻结题面上，没有任何形式或语义削弱。

L5 的精确形态（唯一缺口）：

```lean
-- 取 z(N) 使 s = log D / log z = 3，其中 D 是 A = {u·v·w} 上的分布水平
theorem BSw_sieve (z : ℕ → ℕ) (hz : ∀ N, z N ≤ N/3) :
    ∀ ε > 0, ∃ N₀ ≥ 4, ∀ N ≥ N₀, Even N →
      ((siftedTriples N (z N)).card : ℝ) ≤ modelSum N + ε * ((cands N).card : ℝ)
```

（`siftedTriples` 已定义为「残余与 primorial 互素的盒三元组」，`modelSum` 即冻结模型和。）

`#print axioms` 实测：

```
'…frozen_of_sieve_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'…primeTriples_card_le_cands' depends on axioms: [propext, Classical.choice, Quot.sound]
'…switchSum_le_box_card' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 4. 仓库里现成可用的引擎（盘点，实测行号）

| 件 | 位置 | 用途 |
|---|---|---|
| Selberg `BoundingSieve` API | Mathlib `NumberTheory/SelbergSieve.lean` | 任意非负权重筛 |
| 上界 Rosser 定理 | `RoughFifthMass.lean:8461 siftedSum_le_mainSum_add_upperErrSum_upperRosser` | 上界筛主项+误差Sum |
| Selberg/Buchstab 下界筛 | `RoughFifthMass`（`siftedSum_le_sum_of_upperMoebiusOn`、Suzuki 全套） | 下界筛 |
| BV（素数 AP） | `RoughFifthMass.lean:43576 roughFifthBVSubHalf`（σ<1/2） | 误差项 |
| 反射筛 + 盒几何 + 半素数权重 | `RoughFifthPairSwitch.lean`（本地未跟踪副本，`import Mathlib` 即可编，已由同目录同伴使用） | 可直接抄 ~40 行 |
| 4-因子装配模板 | `Conjectures/Cuts/Task8d07a28158…`（private，1673 行，Ω=4 的 1/20 界） | 装配范式 |

**缺的不是 API，而是**：

1. **三因子集 `A = {uvw}` 的 BV/分布输入**（现有 BV 只对素数 AP；需逐变量或整体推广，~600–900 行）；
2. **盒质量主项评估**（把 `|A|·V(z)·F(s)` 与 `Σ_B 2C₂D(aN)/log p` 对齐，需"三支对数长度"
   分盒 + chamber 计数，~1.5–2.5k 行；同类 `massBound₂` 在 2026-12-04 的 B-FEASIBILITY 里
   估 1.5–2.5k 行）；
3. 装配（~150 行）。

合计 **2.5–4k 行**，但风险不在行数：第 2 条要求 16% 精度（边界余量 0.8%），而现有引擎
在 s≈2.5 处系统性超界 1.19×——**必须先有"三支等长平均"这一步新数学**，否则行数再多也不闭合。

---

## 5. 编译回执

### 5.1 交付文件

```
cd $WS/goldbach-proofs/lean
export GOLDBACH_REAL_LAKE=/usr/local/lean4-v4.36.0/bin/lake
flock -w 900 $WS/.locks/heavy.lock $GOLDBACH_REAL_LAKE env lean --tstack=400000 \
    Scratch/switch/BalancedSwitchReduction.lean
```

* **EXIT=0**（最后一条命令带 `echo EXIT=$?` 实测输出 `EXIT=0`），耗时 **~70 s**
  （`import Mathlib` 后单文件），无 error；仅 2 条 unused-variable 警告。
* **交付字节已单独复编**（直接对 `proofs/atom-hunt/switch/BlueRoughFifthBalancedProductSwitch.reduction.lean`
  跑同一条 `lake env lean --tstack=400000`）：输出 `DELIVERED_EXIT=0`，
  文件 431 行 / 18 310 B，与 Scratch 源字节一致（`diff -q` 无输出）。
* 迭代 6 次，错误类型：`prod_le_prod` 需要 `MulLeftMono ℝ`（本环境 synth 失败 → 删去非必需的
  `one_le_D`）、ℕ 乘法原子导致 `omega` 失败（改为 `set`/`aw` 原子化）、`Nat.minFac_prime`
  要求 `n ≠ 1`（改为 `4 ≤ v*w` 推出）、`Nat.le_mul_of_pos_right` 参数序（改 `pow_le_pow_right₀`）。
* 公理检查用同字节副本 + 追加 4 行 `#print axioms`，结果见 §3。

### 5.2 环境事实（**重要，与交接文档不一致**）

* 交接文档说 `.lake` 已预热 Mathlib 与 RoughFifth 模块，但**实测**
  `Conjectures/Goldbach/RoughFifthMass.olean` **不存在**：
  `.lake/build/lib/lean/Conjectures/Goldbach/` 只有 9 个 olean
  （`RoughFifthBridge`、`RoughFifthPairSwitch`、`RoughFifthPairInterface`、`RoughFifthParityBudget`、
  `FareyCubeSqrtDensityRatio` 等），**无 Mass**。
* 实测 `import Conjectures.Goldbach.RoughFifthMass` 立即失败（7.8 s 报
  `object file … RoughFifthMass.olean … does not exist`）。
* `RoughFifthMass.lean` = **1 978 347 B / 45 427 行**，正是交接文档里「2 MB 模块 **91.60 分钟**、
  峰值 7.5 GiB」的那一档 ⇒ 重建**超**「单文件 ≤40 min」预算；
  本轮**未**重建（避免与同目录其他子代理争 11 GB 内存）。
* 好消息：**冻结题面不 import 那三个模块**（它们只是 gap.imports 建议）。本归约文件只用
  `Mathlib` 即编译通过，所以「olean 缺失」不是证明的形式障碍，只妨碍复用 Mass 的筛引擎。

---

## 6. 所需新引理清单（若 lead 决定立项）

按依赖排序（名前缀建议 `BSw`）：

1. `BSw_weight`：`A = {u·v·w : (u,v,w) ∈ B}` 的集合化（`u<v<w` 唯一分解 ⇒ 权重 0/1）——~80 行。
2. `BSw_rem_bound`：`Σ_{d ≤ D} |#{n∈A : n ≡ N (mod d)} − |A|/φ(d)| ≤ |A|·(log N)^{-A}`，
   `D = N^{1/3}` 或 `N^{1/2−σ}`（三素数积集的 BV；**唯一真正的解析工作**）——~600–900 行。
3. `BSw_mass`：`|A|·V(z)·F(s) ≤ (6/5)·Σ_B 2C₂D(aN)/log p + ε|C|`
   （"三支对数长度"分盒 + 等长平均；**风险最大**：16% 精度 + 需 s=3 的新分布水平）——~1.5–2.5k 行。
4. `BSw_roser`：把 `siftedSum_le_mainSum_add_upperErrSum_upperRosser` 实例化到 `reflectedSieve`——~200 行。
5. `BSw_assemble`：`|B|·V(z)(F(s)+εC₁e²h) + err ≤ (6/5)·modelSum + ε|C|`——~200 行。

合计 **2.5–4k 行**；第 3 条是**研究缺口**，不是工程量缺口。

---

## 7. 建议

1. **不要按"2k 行装配"立项**：2k 行只能给出 `S1 ≤ 5.3·(model/1.2) ≈ 0.20|C|`，对
   `sum ≤ ε|C|` 完全无用（差一个量级，ε 任意小）。
2. 若坚持要拿 173 分：唯一路线是 §6 的第 2+3 条，且第 3 条要先在纸面上把
   `F(3)=2e^γ/3 ≤ 6/5` 的 s=3 水平做出来（需要 `D=z³` 的分布输入，现有 BV 只到 `N^{1/2}`，
   缺口是 1.19×；若改用 brief 的三线性平均，则是未发表论证）。
3. 同目录 `SmallProductSwitchSkeleton.lean`（同伴任务 small-product-switch）结论一致：
   该家族全部卡在**锐上界筛 / parity barrier**。建议 lead 把这两条按同一裁决处理。

---

## 8. 附：数值脚本（唯一权威版本）

`proofs/atom-hunt/switch/num/balanced_switch_numerics.py`（`import numpy`）：

```
python3 balanced_switch_numerics.py 1000000 --c3     # |B|, S1, S2, sum, |C|, C3bal
python3 balanced_switch_numerics.py 100000000        # 10^8 档（C3bal 略，较慢）
```

逐候选集精确枚举（`sieve` + 真实 `D` 因式分解 + 真实 `C`/`C3bal` 计数），非抽样、
非随机。三处实现坑（均已处理，写在这里供复核）：

1. `minFac^5` 在 `np.int64` 上会**溢出**（m 最大 ~2N/3，`m^5` 远超 2⁶³），
   早期脚本因此把「补数为素数/大素因子」的 p 全部漏计，`|C|` 偏小约 20%；
   现在全部用 Python 整数计算。
2. 5-粗糙判定只需试除到 `N^{1/5}`；平衡判定（`minFac^4 > N`）需要真实 `minFac`，
   只对 5-粗糙的少数 m 再试除到 `√m`。
3. w 区间用 `np.searchsorted` 而不是布尔掩码（10⁸ 档掩码会退化成 O(#pairs·#primes)）。

`C3bal` 在 10⁴–10⁷ 与 `S1` 逐点相等（2, 19, 216, 2347），支持「本任务 = balanced Ω=3
子盒的局部模型上界」这一解读。
