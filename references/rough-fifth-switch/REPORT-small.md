# REPORT-small — `L-goldbach-blue-rough-fifth-small-product-switch`

- 日期：2026-12-06（Asia/Shanghai）· 工作区 `$WS=/home/yanshiqwq/.dsh/storages/session-workspaces/20261130-101938-59fd`
- 本目录：`$WS/proofs/atom-hunt/switch/`
- 结论：**未证出，交量化止损报告。** 冻结命题不是该路线（Halberstam 1975 / Chen 型三因子切换）的现有定理的变形，而是要求一个 **系数 1 的平均二素数对渐近上界**（∀ε>0 最终 `count ≤ W + ε|C|`）。三个依赖模块只约束 `C`，完全不涉及 `B`、`W`；仓库已验证树中最近的同类常数是 8（路线 brief 自述经典上筛乘数）/ 3.928（Halberstam）/ 5.66（已验收 shifted-pair cut），均离 1 很远。
- 交付物：
  1. `SmallProductSwitchSkeleton.lean`：可编译（**EXIT=0**，113.0 s，6,369,048 KB），无 `sorry/admit/axiom/native_decide`，`import Mathlib`。它**不**证明冻结命题，而是把全部组合内容证完，并把唯一缺口精确隔离为 `SharpUpperBound 1`；`frozen_statement_of_sharp` 的命题与冻结 statement **逐字符一致**（归一化 507 字符，`EQUAL`）。
  2. 数值评估：`num/smallswitch.cpp`（C++17，精确集合定义）、`num/small.csv`、`num/big.csv`、逐文件回执见下。
  3. 本报告。
- 建议：**不要 claim/submit**。冻结命题强于该路线实际所需（路线只需 `Cut3ecc9e2b` 的 h₁：本盒计数 ≤ |C|/20；经典乘数 8 亦已足够）。若要保留本盒，应改冻结为 h₁ 的 1/20 命题，或标 `challenge_only`。

---

## 1. 冻结命题与本盒对象

冻结 statement（`gb.py show`，`statement_sha256=0cbc1339…359f`）：对每个 `ε>0`，存在 `N₀≥4`，使每个偶数 `N≥N₀` 满足

```
∑_{i∈B(N)} ( [N-a·w 是素数] − 2·C₂·D(aN)/log(N−a·w) )  ≤  ε·|C(N)|
```

其中

- `P = {p ∈ [2,N] : p 素}`，`B = { (u,v,w) ∈ P³ : u<v<w, u⁵>N, u⁴≤N, a=uv, a¹²≤N⁵, (a,N)=1, N<3aw<2N }`；
- `C = {p<N : p 素, N<3p<2N, 1<N−p, (N−p).minFac⁵>N }`；
- `C₂ = ∏'_{p} (p素 ∧ 2<p ? 1−1/(p−1)² : 1)`，`D(m)=∏_{p|m, 2<p}(p−1)/(p−2)`。

特别地，`B` 是三素数有序组，`u>N^{1/5}`、`v>u`、`a=uv≤N^{5/12}`（故 `w ≥ N^{7/12}/3`）；`p=N−aw ∈ (N/3,2N/3)`。

### 1.1 三个依赖模块的实际内容（逐条核对）

| 模块 | 导出定理（原文定位） | 内容 |
|---|---|---|
| `Conjectures.Goldbach.RoughFifthMass` | `RoughFifthMass.lean:45425` | `∃ c>0, ∃ N₀, ∀ N≥N₀, Even N → c·N ≤ |C(N)|·(log N)²`（`C` 的下界） |
| `Conjectures.Goldbach.RoughFifthSquareError` | `RoughFifthSquareError.lean:84` | `∀ N z, 1≤z → z⁵≤N → z·#{p∈C : ¬Squarefree(N−p)} ≤ N` |
| `Conjectures.Goldbach.RoughFifthBridge` | `RoughFifthBridge.lean:46` | `2·#{p∈C : N−p 素} = |C| − ∑_{p∈C}λ(N−p) − 2·#{p∈C : cardFactors(N−p)=3}` |

三者**只出现 `C` 与补数 `N−p` 的因子结构**，没有一条提到 `B`、三素数乘积、`D(aN)`、`log p` 或 `2C₂`。因此：

- `|C|` 的下界（Mass）只作用在 RHS，不能给 LHS 的任何正上界；
- SquareError 与 Bridge 是 `C` 内部的精确/平方误差恒等式，对 `B` 的和无信息；
- 仓库全树检索（`a^12`、`product (product`、`3*a*w`、`primeFactors.filter (fun p => 2 < p)`、`∏' p : ℕ` 等交叉）没有找到任何已验证模块陈述本盒或本模型的界；唯一的同类是四个尚未证明的 sibling switch 冻结命题本身（见 §5）。

**结论：本任务不能从模板建议的三个 import 推出；缺口是解析输入，不是形式化引理。**

---

## 2. 精确数学内容：冻结命题 = 系数 1 的平均二素数对渐近上界

### 2.1 记号

```
count(N) = #{(u,v,w)∈B : N−uvw 是素数}
W(N)     = ∑_{(u,v,w)∈B} 2·C₂·D(uvN)/log(N−uvw)          （冻结 LHS 的"模型和"）
LHS(N)   = count(N) − W(N)
```

（`C++` 程序与 Lean skeleton 都按此实现；见 §4。）

### 2.2 模型 `W` 就是该二线性形式的奇异级数

对固定 `a=uv`、`(a,N)=1`、`a` 奇、`N` 偶，考虑两条线性形式 `w` 与 `N−aw`。按 `q` 逐素数计算 `ω(q)=#{x mod q : x(N−ax)≡0}`：

- `q=2`：唯一类，局部因子 `(1−1/2)/(1−1/2)² = 2`；
- `q>2, q∤aN`：两个不同根，因子 `(1−2/q)/(1−1/q)² = 1−1/(q−1)²`；
- `q>2, q|aN`：`(a,N)=1` 使 `q` 只整除 `a` 或 `N` 之一，根只有 `x=0`，因子 `(1−1/q)/(1−1/q)² = q/(q−1)`。

而

```
2·C₂·D(aN) = 2·∏_{q>2}(1−1/(q−1)²) · ∏_{q|aN, q>2}(q−1)/(q−2)
```

在 `q|aN` 处与上式之比正是 `[q/(q−1)]/[1−1/(q−1)²] = (q−1)/(q−2)`。故 `2C₂D(aN)` **逐局部因子等于**该二线性对的奇异级数。于是标准启发式给出

```
count(N) = (1+o(1))·W(N) ，
```

即 `LHS(N)` 是"实际计数减去奇异级数主项"的**有符号误差**。这也被数值证实（§3：`count/W = 1.041, 1.0017, 0.987, 1.0015, 1.0016`）。

### 2.3 与 `ε|C|` 比较：任意常数因子都不够

数值上 `W/|C|` 约 `4×10⁻⁴ … 1.3×10⁻³`（§3），即 `|C|/W ≈ 8×10² … 2.3×10³`，且两者同为 `N/log²N` 阶，故该比值有界。冻结命题等价于：

> 对每个 `η>0`，最终 `count(N) ≤ (1+η)·W(N)`。

理由：`LHS ≤ ε|C| ⇔ count ≤ W + ε|C| = W·(1 + ε·|C|/W)`，而 `|C|/W` 有界。

由此得到本任务的关键量化结论：

1. **任何固定乘数 `K>1` 的上界都不能证明冻结命题。** 若只有 `count ≤ K·W`（哪怕 `K=6/5`），则 `LHS ≤ (K−1)W`，要它 `≤ ε|C|` 必须 `ε ≥ (K−1)·W/|C|`。用实测 `W/|C| ≈ 1.1×10⁻³`：

| 乘数 K 的来源 | K | 可覆盖的 ε 下界 `(K−1)W/|C|` |
|---|---:|---:|
| **本冻结命题要求** | **1** | **0（所有 ε>0）** |
| balanced/skew 冻结所用的 6/5 | 1.2 | ≈2.2×10⁻⁴ |
| 本地 Rosser 引擎极限（s=2.5, F=2e^γ/s；见下） | 1.42 | ≈4.6×10⁻⁴ |
| Halberstam 1975 切换上常数 | 3.928 | ≈3.2×10⁻³ |
| 路线 brief 自述的经典二线性形式上筛 | 8 | ≈7.7×10⁻³ |

   实测 `N=10¹⁰` 只需 `ε≈1.9×10⁻⁶` 即使冻结式成立；上表任一固定常数都差 **2–4 个数量级**，且 `ε→0` 时差距无界。

2. 故本盒要求的不是"更好的常数"，而是**系数 1 的极限上界**（或带 `o(W)` 误差的上界）——这正是奇偶障碍（parity barrier）所在。仓库已验证树中最近的常数：`ChenG3SwitchedUpper.lean:9886`（已验收，0 sorry）给出 Chen 切换上界 `8·log((1−τ)/τ)·Θ`（`1/3<τ<1/2`，最多约 5.5·Θ）；`Cut0ef69ccf6e3c712145a37d38.lean:8` 给出 shifted pair 上界 `(283/50+ε)·… = 5.66`；Halberstam 1975（本路线 source，Astérisque 24-25, p.281–293）的切换上常数是 3.928（下常数 0.689，见 p.284/287）。三者都 >1，且都是对**不同对象**的常数。以上六条引用均在 `.cache/verified-imports.json` 白名单内。

2'. **线性筛框架本身达不到系数 1。** 一维线性筛上界常数 `F(s)=2e^γ/s`（`s=log D/log z`）。本仓库唯一可用的分布水平是 `RoughFifthMass.lean:43576` 的 BV（`σ<1/2`；主线 `l.45124` 实例化为 `σ=19/40`），配 `z=N^{1/5}` 得 `s≈2.375–2.5`，即 `F≈1.50–1.42`。要 `F(s)≤1` 需 `s>2e^γ≈3.56`，即 `D=z^{3.56}=N^{0.712}`，远超 `N^{1/2}` 的 BV 水平。故系数 1 在本地可见的筛框架内**结构性不可达**；brief 提出的"三线性平均/切换"属未发表论证（同目录 `REPORT-balanced.md` §2 对 balanced 盒独立得到同一结论：本地极限 `F(2.5)=1.42` 对其 6/5 目标仍差 1.19×）。
3. 即使假设 GRH，逐 `a` 的误差约 `X^{1/2+o(1)}`；对约 `N^{5/12}` 个 `a` 求和的累计误差约 `N^{0.72}`，仍远大于 `ε|C| ~ εN/log²N`。因此本命题需要的是**平均意义下**（对 `a` 求和后）的 `o(N/log²N)` 级误差/系数 1 主项，属新的解析数论输入，不是把 BV 水平或 GRH 换进来即可。

---

## 3. 数值评估（精确集合定义，非抽样）

程序 `num/smallswitch.cpp`（C++17，确定性 Miller–Rabin 64 位；`C` 用分段筛）逐字实现冻结定义，对每个 `N` 精算 `|B|`、`count`、`W`、`|C|`、`LHS`。结果（`num/small.csv`, `num/big.csv`）：

| N | \|B\| | count | W | \|C\| | LHS | LHS/\|C\| | W/\|C\| | count/W |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1.0e8 | 5,180 | 562 | 540.069 | 495,835 | +21.93 | +4.42e−5 | 1.09e−3 | 1.0406 |
| 3.0e8 | 5,867 | 1,141 | 1,139.106 | 2,608,153 | +1.894 | +7.26e−7 | 4.37e−4 | 1.00166 |
| 1.0e9 | 33,516 | 2,993 | 3,033.348 | 3,870,194 | −40.35 | −1.04e−5 | 7.84e−4 | 0.98670 |
| 3.0e9 | 134,446 | 22,978 | 22,944.131 | 21,075,174 | +33.87 | +1.61e−6 | 1.089e−3 | 1.00148 |
| 1.0e10 | 490,656 | 39,479 | 39,417.663 | 31,699,502 | +61.34 | +1.93e−6 | 1.244e−3 | 1.00156 |

解读：

- `count/W` 在 0.987–1.041 间，围绕 1；`LHS/|C|` 从 4.4e−5 降到 ~2e−6（1e9 处为负）。**启发式上冻结命题为真**（比值趋于 0），不能数值反驳。
- 对 `ε=10⁻⁶`：在 `N=10¹⁰` 需要 `count/W ≤ 1+8×10⁻⁴`，实测 `1.56×10⁻³`（不满足）；在 `N=10⁹`（`1.00156`）也不满足；在 `N=3×10⁹`（`1.48×10⁻³`）不满足。对 `ε=10⁻⁵`：`N=10¹⁰` 已满足（1.93e−6）。也就是说，冻结命题在每个 `N` 上恰好只能对大于"当前误差/|C|"的 `ε` 成立——这正是"误差→0"的渐近内容。
- 已知常数能覆盖的门槛（用实测 `W/|C|`）：`K=8 → ε≥~8.7e−3`、`K=5.66 → ε≥~5.8e−3`、`K=1.42 → ε≥~4.6e−4`、`K=1.5 → ε≥~6.2e−4`。即使取本地最紧的引擎常数 1.42–1.50，与 `N=10¹⁰` 实测所需的 `ε≈1.9e−6` 仍差 **约 2.4×10²–3.3×10² 倍**；且对更小 `ε` 差距无界。

---

## 4. 已形式化的部分（可编译骨架）与"精确缺口"

文件：`$WS/proofs/atom-hunt/switch/SmallProductSwitchSkeleton.lean`（`import Mathlib`）。

编译回执（`logs/SmallProductSwitchSkeleton.log`，命令 `./compile.sh <file>` 使用 heavy 锁）：

```
63aab5a355c1fcd502568d3669e66c95  SmallProductSwitchSkeleton.lean
EXIT=0
WALL=113.0s
MAXRSS_KB=6369048          (< 8 GB)
```

内容：

- `C₂`, `D`, `B`, `C`, `pval`, `modelSum`, `primeSum`, `lhsSum`：逐字复刻冻结定义（`B` 用 `×ˢ` 写，与 `P.product (P.product P)` 定义相等）。
- `minFac_mul_prime`, `minFac_mul_three`：最小素因子回收。
- `mem_B_iff`, `prime_mem_C`：`i∈B` 且 `N−a w` 素 ⇒ `N−a w ∈ C`。
- `pval_injOn`, `card_prime_le_C`：`B` 中素值三元组到 `C` 的单射，故 `primeSum ≤ |C|`。
- `primeSum_eq_card`, `lhsSum_eq`：`lhsSum = primeSum − modelSum`。
- `lhsSum_le_C_sub_model`：无条件 `lhsSum ≤ |C| − modelSum`。
- `SharpUpperBound c`：缺失的解析输入，定义为
  `∀ε>0, ∃N₀, 4≤N₀ ∧ ∀N≥N₀, Even N → primeSum N ≤ c·modelSum N + ε·|C N|`。
- `main_of_sharp (h : SharpUpperBound 1) : ∀ε>0, … lhsSum ≤ ε|C|`；
  `frozen_statement_of_sharp (h : SharpUpperBound 1) : <冻结 statement 原文>`。

**核对：** 把 `frozen_statement_of_sharp` 的 `let C₂ …` 到 `≤ ε*(C.card : ℝ)` 与 `gb.py show` 的冻结 statement 归一化（去空白、`C₂→C2`）比较：长度均 507，`EQUAL`。

因此，**组合部分已证完；整个缺口就是 `SharpUpperBound 1`**：

> **唯一缺失引理（精确）**：`∀ε>0, ∃N₀, ∀N≥N₀, Even N → count(N) ≤ W(N) + ε·|C(N)|`。

它又等价于（§2.3）"系数 1 的平均二素数对上界"。任何 `c>1` 的 `SharpUpperBound c` 都不足以推出冻结命题（§2.3 第 1 条）。

---

## 5. 与 sibling switch 任务和路线的关系

`.cache/r16/switch_stmts.json` / `balanced_switch.json` 显示同一批四个 173 分冻结命题（`skew`, `balanced`, `early`, `small`），区别仅在 `B` 的区域和模型系数：

| 任务 | 区域 | 模型系数 | 冻结要求等价于 |
|---|---|---:|---|
| small（本任务） | `u≤N^{1/4}, a¹²≤N⁵` | 1 | 系数 1 极限上界 |
| early | `u≤N^{1/4}, a¹²>N⁵, a²≤N` | 1 | 系数 1 极限上界 |
| skew | `u≤N^{1/4}, a²>N` | 6/5 | 系数 6/5 极限上界 |
| balanced | `u>N^{1/4}, a²>N` | 6/5 | 系数 6/5 极限上界 |

`balanced_switch.json` 的 brief 自述："**The classical upper sieve gives a multiplier of at least 8 on this box**"；目标 6/5（two large-product boxes）与 1（two small-product boxes）都是**新解析估计**（"尝试三线性平均"）。本任务（small）是四者中要求最高的两个之一。

路线实际所需的弱命题：已验证 cut `Conjectures/Cuts/Cut3ecc9e2b5217be2acdac94b8.lean:12` 把 `L-goldbach-rough-fifth-triples`（T₃ ≤ 3|C|/10）分解为

- h₁：`(q₁q₂)¹² ≤ N⁵` 的三因子候选 ≤ `|C|/20`（`Cuts/…:17` 起）；
- h₂：双线性核 `N⁵ < (q₁q₂)¹²` 的三因子候选 ≤ `(1/4−δ)|C|`。

本任务的 `B`（素性 `p` 的 3 因子补数、且 `u>N^{1/5}`, `a¹²≤N⁵`）通过 `minFac` 恢复正是 h₁ 所数集合的子集。因此：

- 本任务 ⇒ h₁（取 `ε≪1/20` 即可）；
- 但 h₁ 用经典乘数 8 就能达到：`8·W ≈ 8·(1.1e−3)|C| = 8.8e−3|C| < |C|/20 = 5e−2|C|`。所以**路线的全局预算不需要本冻结命题的 ε 形式**；本命题是把 h₁ 的常数从 8 压到 1 的探索性加强。

---

## 6. 所需新引理清单（若日后继续）

1. **L1（核心）**：`∀ε>0, ∃N₀, ∀N≥N₀, Even N → count(N) ≤ W(N) + ε|C(N)|`。
   —— 即 `SharpUpperBound 1`。等价于平均二素数对的系数 1 上界；不能用任何固定乘数上筛替代。
2. **L2（逐 a 的二线性形式上筛，系数 1+η）**：`∀η>0, ∃N₀, ∀N≥N₀, ∀ a=uv (u>N^{1/5}, u<v, a≤N^{5/12}, (a,N)=1),`
   `#{w 素 : N<3aw<2N, N−aw 素} ≤ (1+η)·2C₂D(aN)·∑_{w 素, N<3aw<2N} 1/log(N−aw) + Err(a)`。
   经典上筛给的是乘数 ≥8（brief 自述）；需要新的“三线性平均/切换”论证把乘数降到 1，且 `∑_a Err(a) ≤ ε|C|`。
3. **L3（平均误差/BV 型输入）**：对 `a≤N^{5/12}` 的 `Err(a)` 求和给出 `o(N/log²N)`；这需要比对偶/大筛水平 `5/12` 更强的平均分布输入（现有 `ChenG3SwitchedUpper` 只用经典 BV 且常数 8）。
4. **L4（模型求值，低难度）**：`D` 可乘性与局部因子恒等式 `2C₂D(aN) = ∏_q …`（本报告 §2.2），以及 `∑_{i∈B} 1/log p` 的初等渐近。
5. **已有、可直接引用**：`RoughFifthMass`（`|C| ≥ cN/log²N`）、`RoughFifthSquareError`、`RoughFifthBridge`。本任务的 RHS 只需 `|C|` 的下界，这一项**已经具备**。

---

## 7. 逐文件回执

环境/题面：

- `XDG_CONFIG_HOME=$WS/.xdg/config XDG_STATE_HOME=$WS/.xdg/state python3 $WS/.cache/r16/gb.py show L-goldbach-blue-rough-fifth-small-product-switch` → 173 分（r16 缓存；live 现为 184）、`statement_sha256=0cbc1339…`、`depends_on` 三模块。
- 同命令 `prepare` → `target_module=Conjectures.Goldbach.BlueRoughFifthSmallProductSwitch`，模板 `import Mathlib` + `by classical exact …`。
- `.cache/r16/switch_stmts.json`（四 sibling 冻结 statement，长度/结构对比）、`.cache/r16/balanced_switch.json`（含 “classical upper sieve ≥8” brief）。

已验证模块（只读）：

- `goldbach-proofs/lean/Conjectures/Goldbach/RoughFifthMass.lean:45425`（导出定理；45,427 行；本机 `.lake` **无** 其 olean）。
- `…/RoughFifthSquareError.lean:84`（87 行）。
- `…/RoughFifthBridge.lean:46`（110 行；`.lake/build/lib/lean/…/RoughFifthBridge.olean` 存在）。
- `…/RoughFifthParityBudget.lean:49`（团队的 `bridge_identity`，未跟踪文件，只读参考）。
- `…/Cuts/Cut3ecc9e2b5217be2acdac94b8.lean:12`（h₁/h₂ 分解，已验收）。
- `…/Cuts/Cut0ef69ccf6e3c712145a37d38.lean:8`（283/50 = 5.66 shifted-pair 上界）。
- `…/Goldbach/ChenG3SwitchedUpper.lean:9886`（已验收、0 sorry，Chen 切换常数 8）。
- `…/Goldbach/RoughFifthMass.lean:43576`（`roughFifthBVSubHalf`，BV 水平 `σ<1/2`；`l.45124` 实例化为 `19/40`）、`:45124`。
- 同目录 `REPORT-balanced.md` / `BlueRoughFifthBalancedProductSwitch.reduction.lean`（子代理 `switch-balanced` 的独立判决与归约文件，用于交叉核对）。
- 本机 `.lake/build/lib/lean/Conjectures/Goldbach/` 中 `RoughFifthMass.*`、`RoughFifthSquareError.*` **缺失**；若强行 import 三模块需先构建 Mass（2 MB/45k 行），本次按题面模板用 `import Mathlib` 避开。

数值：

- `num/smallswitch.cpp`（C++17 源码，编译 `g++ -O2 -std=c++17`）；`num/small.csv`、`num/big.csv`（上表）；复现：`./smallswitch 100000000 300000000 1000000000 3000000000 10000000000`。

形式化/编译：

- `SmallProductSwitchSkeleton.lean`（本目录；`wc -l` 见下）；`compile.sh`；`logs/SmallProductSwitchSkeleton.log`（md5 `63aab5a3…`，EXIT=0 / 113.0 s / 6,369,048 KB）。
- 无 `sorry`, `admit`, `axiom`, `native_decide`（`grep` 唯一命中是文件头注释里的说明文字）。
- `goldbach-proofs/lean` 的 `git status --short` 与开工时一致（仅既有未跟踪文件；**未改任何受跟踪文件**）。

---

## 8. 为什么是止损而不是"再试试"

- **逻辑缺口是解析常数，不是形式化难度**：骨架已经把 `B→C` 单射、最小素因子回收、`LHS = count − W`、条件归约全部证完；剩下的 `SharpUpperBound 1` 是一个具体的、众所周知的开放型估计。
- **常数不可弥补**：冻结命题要求 `ε` 任意小，任何 `count ≤ K·W`（`K>1`）都只能覆盖 `ε ≥ (K−1)W/|C| ≈ (K−1)·10⁻³`。本地 Rosser 引擎的极限是 1.42–1.50（纸面推演，未对本题形式化；同目录 balanced 报告 §2）、已验证同类上界 5.66 / 3.928、经典二线性式 8 —— 连"压到 6/5"都尚未做到，更不用说 1；且线性筛 `F(s)>1` 对一切 `s<3.56` 成立。
- **不是可反驳命题**：数值上 `count/W → 1`（0.987–1.041），`LHS/|C|` 已降到 ~10⁻⁶ 量级并随 `N` 减小；因此这是真的前沿命题（或至少不可用现有数据反驳），应保留为 open/challenge，而不是 claim 后失败。
- **与 balanced 盒的数值差别**（供 lead 裁决参考）：balanced 盒的 6/5 模型系统性高出真值约 19%，`sum<0` 稳定（见 `REPORT-balanced.md` §1），其难点只在"把乘数压到 1.2"；本 small 盒的模型几乎正中真值（`count/W≈1`），**没有这 19% 的余量**，必须真正拿到系数 1 的极限上界，因此比 balanced/skew 更硬。
- **路线不需要它**：见 §5，h₁ 的 1/20 形式已足够 T₃ ≤ 3M/10 的预算安排；建议 desk 用 `Cut3ecc9e2b` 的 h₁ 形式替换本 ε 形式，或明确标 `challenge_only`。

止损判定：**在 3 天预算内无法从已验证树（3 个 import + 全站已核验 Conjectures.*）构造证明；缺口的量化规模为：本地可用的最紧上筛乘数 1.42–1.50（经典二线性式 8），而冻结命题在 ε→0 时要求极限乘数 1；任意固定乘数均无效，且线性筛 `F(s)>1` 对一切 `s<3.56` 成立。属新解析数论研究，不应 claim/submit。**
