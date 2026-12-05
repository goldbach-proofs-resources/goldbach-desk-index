# Erdős «-v2» 反证审计日志

- 工作区：`/home/yanshiqwq/.dsh/storages/session-workspaces/20261130-101938-59fd`
- 轮次：R1（2026-12-05）
- 纪律：只读平台（GET）；未 claim、未 submit、未改仓库；未写任何 `Refute*.lean`。
- 结论一句话：**R1 未找到可写 Lean 的反例。p501-v2 有外部完整证明（Glazer comparator challenge 的 Solution.lean）；p317/p695/p820-v2 的冻结命题与原题/原形式化逐项等价，均属开放问题；有限计算只给出“无小反例”，不足以 `¬` 冻结命题。**

## 0. 环境与可复现证据

- Lean 4.36.0 + 本地 `goldbach-proofs/lean` Mathlib 锁定版本可用：`lake env lean --version` EXIT=0。
- 四个冻结命题全部在 Lean 中 **elaborate 通过**（`example : <statement> := by sorry`，EXIT=0）：
  - `tmp/erdos-audit/SanitySmall.lean`（p317/p695/p820，3 个 `sorry` warning，EXIT=0）
  - `tmp/erdos-audit/Sanity501.lean`（p501，1 个 `sorry` warning，EXIT=0）
- 冻结 API JSON 已存 `tmp/erdos-audit/erdos-pXXX-v2.json`；原 formal-conjectures 模块存 `tmp/erdos-audit/orig-XXX.lean`。
- 平台 API 取到的 points 与任务书略有差异（API: p501=914, p317=919, p695=919, p820=919；任务书: 891/897/897/897），不影响审计。

## 1. `L-erdos-p501-v2`（优先级 1）——**不是反证候选，外部已有完整证明**

### 1.1 冻结陈述
API JSON `tmp/erdos-audit/erdos-p501-v2.json`，`statement` 是三项合取：

1. `¬ (ZFC ⊨ᵇ Erdos501)`
2. `¬ (ZFC ⊨ᵇ ∼Erdos501)`
3. `∀ A : ℝ → Set ℝ, (∀ x, IsClosed (A x)) → (∀ x, volume (A x) < 1) → ∃ X : Finset ℝ, X.card = 3 ∧ (X : Set ℝ).Pairwise (fun x y => x ∉ A y)`

`brief` 明确说第一问用两条语义非蕴含形式化，第二问要求恰好三个独立实数且不要求有界性。

### 1.2 来源与外部完整证明
- 冻结 `source`：`https://github.com/elliotglazer/erdos501/blob/218d1c1e46f77d4db80e566d1721782e85b94a17/Challenge.lean`
- 已下载 `tmp/erdos-audit/Challenge.lean`（31,964 B）。这是一份 **comparator challenge 的 trusted statements**，Part B 有 7 个目标（第 4/5 个正是两条非蕴含，第 2 个是 closed size 3）。
- 同 commit 的 `Solution.lean`（2,960 B，`tmp/erdos-audit/Solution.lean`）逐条证明：
  - `erdos501_not_refutable : ¬ (ZFC ⊨ᵇ ∼Erdos501)`（L63）
  - `erdos501_not_provable : ¬ (ZFC ⊨ᵇ Erdos501)`（L66）
  - `erdos501_independent : ¬ (ZFC ⊨ᵇ Erdos501) ∧ ¬ (ZFC ⊨ᵇ ∼Erdos501)`（L69）
  - `erdos501_closed_size3`（L44）委托 `Erdos501.erdos501_ncard_three`
- `Erdos501/FOL/Independence.lean`（3,416 B）是独立性证明的包装：用 Flypitch4 的 Boolean-valued models + completeness，给出两个 `ModelType`，分别满足 `Erdos501` 与其否定；全文无 `sorry`/`axiom`。
- `Erdos501/Closed.lean`（32,449 B）实现 NPS87 的闭集无限独立集，`grep sorry/admit/axiom` 无命中。
- `erdosproblems.com/501` 页面（2026-09-03 编辑）也写明：Glazer 证明了第一问独立于 ZFC；NPS87 证明了闭集情形存在无限独立集（因而 size 3）。

### 1.3 形式化对照（关键：没有 p640 式量词/范围偷换）
- 第 1/2 项与 Challenge.lean L596/L603 **逐字同义**；仅把 `Func`/`Rel` 归纳类型改成 arity-indexed `Bool`/`Unit` 语言：
  - arity 0: `false`↦`∅`，`true`↦`ω`
  - arity 1: `false`↦`𝒫`，`true`↦`⋃`
  - arity 2: `Unit.unit`↦有序对；关系 arity 2: `Unit.unit`↦`∈`
  - `collectionAxiom` 的 `⟨n+k, by omega⟩` 换成 `Fin.ofNat _ (n+k)`；逐个检查所用索引都严格小于所在 `BoundedFormula` 的深度，不会回绕。
- 第 3 项：Challenge.lean 的 `erdos501_closed_size3` 用 `∃ X : Set ℝ, 3 ≤ X.ncard ∧ X.Pairwise ...`；冻结用 `∃ X : Finset ℝ, X.card = 3 ∧ (X : Set ℝ).Pairwise ...`。二者等价：`ncard ≥ 3` 给出 3 元子集，`Pairwise` 对子集遗传；反向 `Finset.card=3` 立即给出 `ncard=3`。
- 外部 `erdos501_sentence_faithful`（Challenge.lean L615）还把一阶句子在 `ZFSet` 中化为 Mathlib 级第一问，进一步排除“句子偷换”。
- 结论：**p501-v2 的数学内容为真（在外部 Solution 可信的前提下）；不是反例候选。** 若平台要求“从零复现”，那是 ~30 KB 的 forcing/Boolean-valued model 移植，不是反证。

## 2. `L-erdos-p317-v2`——**形式化忠实；两个合取都是原题开放问题；有限搜索无等式反例**

### 2.1 冻结陈述与原文对照
- 冻结：`tmp/erdos-audit/erdos-p317-v2.json`
- 原 formal-conjectures：`tmp/erdos-audit/orig-317.lean`
  - `erdos_317` L37：`∃ c > 0, ∀ n ≥ 1, ∃ δ : Fin n → ℚ, Set.range δ ⊆ {-1,0,1} ∧ 0 < |∑ δ_k/(k+1)| ∧ ... < c/2^n`
  - `erdos_317.variants.claim2` L50：`∀ᶠ n in atTop, ∀ δ, ... lhs ≠ 0 → lhs > 1/(Icc 1 n).lcm id`
  - L96–L104：n=4 的 `counterexample`：`1/2 - 1/3 - 1/4 = -1/12`，说明 **claim2 的严格 `>` 在小 n 失效**，故原题要求 `∀ᶠ`。
- 冻结把两问合取，并把 `lhs` 从 ℝ 改成 ℚ 的 `size`，最后 cast 到 ℝ 比较：
  - 对固定 n，`∑ δ_i/(i+1)` 是有理数，`|·|` 与 cast 到 ℝ 交换，故 `(size δ : ℝ) = lhs`；
  - 第二合取用 `(1:ℚ)/L < size δ`，与原 `lhs > 1/(L:ℚ)` 相同；
  - `allowed` 与 `Set.range δ ⊆ {-1,0,1}` 等价。
- **没有量词/常数/范围偷换。** n=4 的例外被 `∀ᶠ` 正确排除。

### 2.2 精确计算（最小非零分子 `F(n)`）
定义 `L_n = lcm(1..n)`，`F(n) = min_{δ≠0, δ_i∈{-1,0,1}} |∑ δ_i L_n/(i+1)|`。则 `size_min = F(n)/L_n`；第一合取要求 `F(n) < c L_n/2^n`（即 `c > F(n)2^n/L_n`），第二合取要求 `F(n) > 1` 对足够大 n。

- 程序：`proofs/atom-hunt/erdos/p317_min.cpp`（meet-in-the-middle，n≤32 精确）。
- 结果（n=1..32）：
  - `F(1..4) = 1,1,1,1`；**n=1..4 有 ±1 等式**（n=4 即 1/2-1/3-1/4=-1/12）。
  - `F(5..32) = 2,2,4,7,4,3,12,12,9,9,9,18,46,46,874,874,874,299,399,399,1995,1995,460,460,13340,13340,2057,4114`。
  - 即 **n=5..32 没有 `F(n)=1`**，第二合取在这段全成立。
- `F(n) 2^n / L_n` 的最大值在 n=21：`874·2^21/232792560 = 7.8736`；n=20 为 3.937，n=30 为 6.150，n=32 仅 0.122。若只看 n≤32，`c=8` 即可满足第一合取。
- 与 erdosproblems.com/317 讨论帖（`https://www.erdosproblems.com/forum/thread/317`）中 StijnC 的独立计算一致：`F(19)=F(21)=874, F(22)=299, F(25)=1995, F(28)=460, F(29)=F(30)=13340, F(31)=2057, F(32)=4114`。这是强交叉验证。

### 2.3 为什么不能据此写反证
- 第一合取是 `∃c`；有限 n 的数据只能排除小 c，不能排除“某个更大的 c”。要反证必须证明 `F(n)2^n/L_n` **无界**，这等价于证明一个强 Diophantine 下界；讨论帖只给出弱上界 `2^{-n(logloglog n)^{1+o(1)}/log n}`（比 `c/2^n` **大**，方向不对）和“随机模型”启发式，**不是证明**。
- 第二合取是 `∀ᶠ n`；即使找到一个大 n 的等式，也不能否定“最终”；要反证需要无限多个等式或构造无限族。n≤32 没有任何等式。
- 结论：**p317-v2 无形式化漏洞；R1 无可写反例。** 若要继续，唯一有价值的方向是找 `F(n)=1` 的无限族或证明 `F(n)2^n/L_n` 无界；两者都是研究级。

## 3. `L-erdos-p695-v2`——**形式化忠实；第一问开放；有限链无反例**

### 3.1 对照
- 冻结：`tmp/erdos-audit/erdos-p695-v2.json`
- 原 formal-conjectures：`tmp/erdos-audit/orig-695.lean`
  - `erdos_695` L39：`∀ q, StrictMono q → (∀i, Prime(q i)) → (∀i, q(i+1)%q i=1) → Tendsto (fun k => (q k : ℝ)^(1/k : ℝ)) atTop atTop`
  - `erdos_695.variants.upperBound` L54：`∃ q, chain q ∧ ∃ o =o[atTop] 1, ∀k, q k ≤ exp((k+1)(log(k+1))^(1+o k))`
- 冻结把 `1/k` 改成 `1/(k+1)`：这是把 0-indexed `p` 对应到原 1-indexed `q_{i+1}`，极限不变；对任意 `q_k→∞`，`q_k^{1/(k+1)} = (q_k^{1/k})^{k/(k+1)}`，两个“趋于 ∞”的断言等价。
- 上界：`∀ε>0, ∀ᶠ i, p_i ≤ exp((i+1)(log(i+1))^{1+ε})` 与 `1+o(1)` 标准等价；`i+1` 对应原题 1-indexed k。
- **没有常数/量词偷换。**

### 3.2 有限反例搜索
- 用筛法枚举 p≤10^6、长度 ≤14 的链；对 C=2,3,4,10 找 `p_{i+1} ≤ C·p_i` 的最长有限链：
  - C=2：`[2,3]` 长度 2。
  - C=3/4：`[89,179,359,719,1439,2879]` 长度 6（每一步 `2p+1` 为素数，Cunningham 链）。
  - C=10：`[2,5,11,89,179,359,719,1439,2879]` 长度 9。
- 这说明有限“慢链”存在，但**无限**慢链（如无限 Cunningham 链）是开放问题；不能从有限链推出 `lim p_k^{1/k} < ∞`。erdosproblems.com/695 页面也把上下界都标为开放/猜想。
- 结论：**p695-v2 无形式化漏洞；R1 无反例。**

## 4. `L-erdos-p820-v2`——**形式化忠实；两条增长界均为开放/部分已证；反例搜索无果**

### 4.1 对照
- 冻结：`tmp/erdos-audit/erdos-p820-v2.json`
- 原 formal-conjectures：`tmp/erdos-audit/orig-820.lean`
  - `H` L47、`K` L55、`erdos_820`（H=3 无穷）L127、`log_log_exponent` L142、`two_pow_upper` L162、`erdos_lower` L175。
- 冻结的 `H/K/bound` 与原定义逐项相同：`H n = sInf {l | ∃k, 2≤k ∧ k<l ∧ Coprime(k^n-1,l^n-1)}`，`K n` 同理；`bound n c = exp(n^{c/loglog n})`；`{n | H n=3}.Infinite`；两条 `∃c>0, ∀ε>0` 的 lower/upper（same c）。
- 唯一的“局部”差异是原文件把 `H_spec`、`H_eq_three_iff` 等 API 引理单列，冻结只取主断言；不影响命题。

### 4.2 数值
- `H(n)`（n=1..40，程序 `proofs/atom-hunt/erdos/p820_H.py`）：
  `3,3,3,6,3,18,3,6,3,12,5,65,3,3,3,34,3,42,3,30,3,23,5,65,3,3,3,30,3,154,3,80,5,3,7,1406,3,3,3,165`。
- `K(n)`（n≤40，直接搜索）：前三项 `2,3,3`，n=4 为 15，n=6 为 21，n=12 为 1365，n=16 为 765，n=20 为 1815，等等；未见“K(n) 大到足以否定最终上界”的迹象（但这只是有限数据）。
- `H(n)=3` 在 n≤500 中有 215 个（密度约 0.43，分区间稳定），支持 `{n | H n=3}.Infinite`；但这是计算证据，不是证明。
- erdosproblems.com/820 讨论帖（`forum/thread/820`）：van Doorn 给出 `H(n) > exp(n^{c/loglog n})` 无穷多次的证明 sketch（基于 Adleman–Pomerance–Rumely 的 `ω*(n)` 下界），并提到 Price 的 proof claim 表明 `log 2 + ε` 不可行；这与冻结 lower 的方向一致，但 upper 仍是开放。
- 结论：**p820-v2 无形式化漏洞；R1 无反例。** 反证 upper 需要证明“不存在最终上界”，反证 lower 需要推翻 van Doorn 的 sketch；均非有限计算可及。

## 5. 为什么没有写 Lean refutation 文件

- 四个冻结命题都 elaborate 通过，且与原题/原形式化逐项对照后未发现 p640 式偷换。
- p501 有外部 `Solution.lean` 完整证明（独立性 + closed size 3）；p317/p695/p820 的有限搜索只到“无小反例”，不足以构造 `¬` 的证明。
- 若强行写 `¬` 文件，只能得到“在某个有限 n 上违反某个子句”，而冻结命题的量词（`∃c`、`∀ᶠ`、`Infinite`）会吸收有限反例——这正是需要避免的“伪造反例”。
- 因此本轮不产生 Lean 提交；`proofs/atom-hunt/erdos/` 仅保留审计脚本与日志。

## 6. 下一轮（R2）建议

1. **p317**：把 `F(n)` 搜索推到 n=36–40（利用 n≥33 时 `L_n` 不变的结构做增量 meet-in-middle），并尝试找 `F(n)=1` 的无限族；若找不到，转为对第一合取 `F(n)2^n/L_n` 的无界性做启发式/文献核查（Kovac–van Doorn、#320）。
2. **p695**：核查是否存在已知的“无限 Cunningham 链”条件性结果；若只有有限链，则不能反证。
3. **p820**：核查 upper 是否已有反例/证明 claim（Price 的 claim 内容），重点看 `K` upper；lower 的 van Doorn sketch 是否可形式化。
4. **p501**：若要做，只能走“移植外部 Solution”的证明路线，不是反证；R1 已判定不是反证候选。

## 7. 证据文件清单

- `tmp/erdos-audit/erdos-p{317,501,695,820}-v2.json`：冻结 API 响应。
- `tmp/erdos-audit/orig-{317,501,695,820}.lean`：原 formal-conjectures 模块。
- `tmp/erdos-audit/Challenge.lean`、`Solution.lean`、`ext-Independence.lean`、`ext-Statement.lean`：p501 外部 challenge/solution/独立性包装。
- `tmp/erdos-audit/SanitySmall.lean`、`Sanity501.lean`：四个冻结命题的 Lean elaboration 检查。
- `proofs/atom-hunt/erdos/p317_min.cpp`、`p317_search.py`、`p820_H.py`：数值搜索程序。
- `tmp/erdos-audit/thread-317.html`、`thread-820.html`：讨论帖原文（含 F(n)、van Doorn sketch）。

---

# R2（2026-12-05，lead 指定：p501-v2 可移植性评估）

## 8. 外部 `Solution.lean` 定位

- 仓库：`https://github.com/elliotglazer/erdos501`
- commit：`218d1c1e46f77d4db80e566d1721782e85b94a17`
- `Solution.lean`：`https://github.com/elliotglazer/erdos501/blob/218d1c1e46f77d4db80e566d1721782e85b94a17/Solution.lean`
- `Challenge.lean`：`https://github.com/elliotglazer/erdos501/blob/218d1c1e46f77d4db80e566d1721782e85b94a17/Challenge.lean`
- 文件：
  - `Solution.lean`（2,960 B）：7 个 target 的证明入口；L44/L63/L66/L69 分别是 closed size3、not_refutable、not_provable、independent。
  - `Challenge.lean`（31,964 B）：trusted statements（含 `sorry`，by design）。
  - 完整源码已拉到 `tmp/erdos-audit/ext/`（tarball 1.04 MB，解压 3.02 MiB）。
- 外部状态：`docs/STATUS.md` 声明 "complete"，但明确是在 **Lean v4.34.0-rc1 / Mathlib `355bc1e0...`** 的 pin 上；本 desk 是 **Lean 4.36.0 / Mathlib `fc4f59e5...`**。

## 9. 依赖/可移植性硬指标

### 9.1 依赖闭包（从 `Solution.lean` 出发，解析所有 `import`）
- 69 个 Lean 文件；原始字节 **2,155,844 B = 2.056 MiB**。
- 去掉注释/空行后 **1,687,086 B = 1.609 MiB**；去掉全部空白约 **1.49 MiB**。仅按“文件字节”看，**勉强**能塞进 2 MiB（但见 9.3/9.4）。
- 其中 `Flypitch4/` 56 文件、**2.15 MiB**；`Erdos501/` 14 文件、124 KB。`Solution.lean` 本身只有 2.96 KB，**不是自包含证明**，全部重量在 Flypitch4 的 Boolean-valued model/forcing。
- `verified-imports.json`（6701 条）中 `Erdos501`、`Flypitch`、`P501`、`FOL` 出现次数均为 **0**；desk 没有把该外部库列为已验证模块。
- 任务 `imports` 字段为空；AGENTS 的社区闭包上限 16 个模块——本闭包 69 个，即便把外部库整体认证也超过 16。

### 9.2 4.36 兼容性实测（desk 的 Lean/Mathlib 直接编译外部源码）
- 用 desk Mathlib 的 `LEAN_PATH`、`lean --root=ext` 编 `Flypitch4/ToMathlib.lean`：
  - 编译到 L485 报 **1 个名字冲突**：`Set.ne_empty_of_subset` has already been declared（4.36 Mathlib 已有同名 lemma）。其余大量 `push_neg`/`if_pos` 只是 deprecation warning。
- 用 desk 的 `lake env lean` 编 `Erdos501/Closed.lean`（NPS 部分，32,449 B）：
  - L389 报 **Invalid projection**（`ht` 的类型是 `(?m.1193 𝒮).1 t`，不再是被投影的常量形式），是 4.36 的 elaboration/API 变化；至少还有后续文件未测。
- 结论：4.36 移植不是“改 import 即可”，需要逐文件修 API；`ToMathlib` 一个、`Closed` 一个只是**已见**的最早错误，不能据此低估全量。

### 9.3 冻结 `statement` 与外部命题不是 defeq
- 外部 `Erdos501/FOL/Statement.lean` 的语言是归纳类型：
  `inductive Func : ℕ → Type | emptyset | omega | powerset | union | pair`，
  `inductive Rel : ℕ → Type | mem`。
- 冻结 p501-v2 的语言是 arity-indexed：
  `L := ⟨fun n => match n with | 0 => Bool | 1 => Bool | 2 => Unit | _ => Empty, fun n => match n with | 2 => Unit | _ => Empty⟩`。
- 两者**同构但不同一**：外部 `Erdos501.FOL.ZFC`/`Erdos501` 的定理不能直接 `exact` 到冻结的 local `let ZFC`/`Erdos501`。需要构造 `L ≃ᴸ L'`、把 `ZFC`/`Erdos501` 沿 `LEquiv.onTheory/onFormula` 运输，并证明冻结的定义是外部的像；Mathlib 有 `LEquiv`/`LHom.onTheory`，但这仍是新增的 transport 证明，不是零成本。
- 第二合取（closed size3）也不完全 defeq：外部用 `Set.ncard ≥ 3`，冻结用 `Finset.card = 3`；可从外部定理抽 3 元子集，但需几行。

### 9.4 单文件化不是简单 cat
- 69 个模块包含大量 `private` 声明、`namespace`/`section`/`open`/`set_option`；Lean 的 `private` 是文件作用域，直接拼接会让同名 private 冲突/可见性变化，需要重命名或重构。
- 去掉 `import` 行后，依赖顺序、`autoImplicit` 设置（外部 Flypitch4 默认，Erdos501 是 false）、`maxRecDepth` 等都要在一个文件里重排。
- 粗略估计：即使 4.36 的 API 错误全部机械修复，单文件化 + transport 也是 **3–5 天**的工程，不是 R2 的 1 天；全量编译时间/内存在 30 min/6 GB 红线内也**未验证**（Flypitch4 强制/测度代数部分很重）。

## 10. 移植计划（≤10 行；仅在“平台允许外部库/放宽单文件”时成立）

1. checkout 外部 commit `218d1c1...`，复制 `Erdos501/` + `Flypitch4/` 到临时项目，pin 到 desk 的 Lean 4.36/Mathlib `fc4f59e5`。
2. 修 4.36 API：先修 `ToMathlib` 的 `Set.ne_empty_of_subset` 冲突、`Closed.lean` L389 投影；再逐模块编译，记录所有 error。
3. 只保留 `Solution` 的 69 文件闭包，按拓扑序去 import/去注释，处理 private/namespace 冲突。
4. 定义 `LEquiv`（外部 `Func/Rel` ↔ 冻结 `Bool/Unit`），把外部 `ZFC`/`Erdos501` 映射到冻结定义；证 `onTheory`/`onFormula` 的像相等。
5. 用外部 `erdos501_independent` 得冻结前两合取；用外部 `erdos501_closed_size3` 抽 3 元 Finset 得第三合取。
6. 单文件目标：`import Mathlib` + 以上；≤2 MiB；`--tstack=400000`；记录编译时间/RSS。
7. 如果编译通过且 <30 min/<6 GB，交付单文件；否则停在“外部已验证但不可在 desk 单文件复现”。

## 11. R2 结论（卡点与替代方案）

- **卡点 1（政策/闭包）**：外部库 69 模块、2.15 MiB Flypitch4，不在 `verified-imports`；desk 的 16 模块闭包 + 单文件 2 MiB + 只允许 Mathlib/已验证模块，三者同时挡住“直接 import”。单文件字节去掉注释后约 1.61 MiB 虽在 2 MiB 内，但 69 模块的 private/namespace/编译顺序不是 cat 可解。
- **卡点 2（工具链）**：外部 pin 是 Lean 4.34-rc1/Mathlib `355bc1e`；desk 是 4.36.0/`fc4f59e5`。已实测两处 4.36 错误（`ToMathlib` L485、`Closed` L389），需要逐文件移植；不是“copy 即编译”。
- **卡点 3（陈述不同一）**：冻结用 `Bool/Unit` arity-indexed 语言，外部用 `Func/Rel` 归纳语言；非 defeq，需要 `LEquiv` transport 和 `Finset.card=3` 的桥接。
- **替代方案 A（推荐给 lead 决策）**：把外部 `Erdos501`/`Flypitch4` 作为**平台级已验证依赖**走维护者/PR 审核（不是任务单文件）；但这需要平台放宽 16 模块闭包，且外部库要先 4.36 移植，周期以周计。
- **替代方案 B**：只移植 `Erdos501/Closed.lean`（NPS87，32 KB，Mathlib-only）到单文件，能证第三合取；但前两合取（独立性）仍缺，**不能拿 891 分**，不建议作为提交。
- **替代方案 C**：彩票止损。R2 未能在 1 天内把 p501 变成可提交的单文件；R1 已确认其余三条不是反证候选。

**R2 最终判定：p501-v2 不可在 desk 现有单文件/import 政策下直接移植；不开始无效移植，不再消耗预算。**
