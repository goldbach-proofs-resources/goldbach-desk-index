# 非 Goldbach 分站机会 Triage（纸面评估）

快照：2026-12-05T01:00Z（09:00 +08）。数据源：`tools/goldbach.py tasks`（5 站 live pool）、
`/goldbach/verified-imports.json`（6,701 个已核验模块，2026-12-05 08:20 拉取）、
仓库快照 `a1b76eb1`（`lean/Conjectures/*`，4,095 个 `Cuts/Task*` 文件）、
`research/problems/<site>/routes/*` 路线源文件。**全程只读：未编译、未 claim、未 submit、未改仓库。**

**结论先行：0/413 个 free 任务达到「现在可开工」门槛。** 三个大站都有成规模的 Cert 证书
（square-packing 168、no-three-in-line 168、quadratic-primes 167），但**只有 square-packing 的
free 任务仍是「几何证书」形状**——而它们恰好是单点加权证书方法论在 4.661 处已被自家核验模块
否死之后、要求把下界从 4.66044 直接推到 Bidwell 最优值（4.67553009）的精确常数切题，即
「证明 17 方块最优性」，不是证书题。其余四站是研究级解析/组合数论，或已被别人以更难的切题锁死。
值得投入的最多是 1 个 1 周以内的**验证型试点**（见 §3），不建议把本节点主力迁过去。

---

## 1. 分站现状

| 站点 | free/总 | 分值带 | 主要 family | 已核验模块（站内） | 一句话现状 |
|---|---|---|---|---|---|
| square-packing | 9 / 35 | 2,673–3,785 | seventeen-square-frontier（17 块装填上下界） | **190**（168 `Cert*` + 22 路线模块） | 4.661 下界的加权点证书路线已被自家 `SeventeenWeightedSites4661Refute` **证否**；9 个 free 全是 4.67553 精确常数切题 |
| no-three-in-line | 25 / 44 | 2,674–4,704 | density-gain（四平移抛物线）、2-period fold/HJSW、抽样净增益、三色模板 | **198**（168 `Cert*` + 30 路线模块） | fold 路线已整条闭合（恰好 3/2）；free 全是「超过 3/2 一个固定 d」的切题，全部对无界素数/无界网格量化 |
| quadratic-primes | 54 / 73 | 517–4,704 | lpf-endpoint/next、Levent GRH 路线（explicit-correlation / prime-value / sieve）、红蓝队 | **310**（167 `Cert*` + 143 路线模块） | 证书/筛法基础设施最厚，但 free 全是解析互补半：`P(n²+1)>n^1.32301` 无穷次、GRH 型低频和、红队平均筛余项 |
| odd-perfect | 12 / 15 | 517–1,066 | blue-factor-chains（Dickson 型因子链）、red-escape | **5**（repo 快照内 0 个站点文件） | 只剩终点与重活；5 个「种子」已证，无本地可复用基建 |
| erdos | 313 / 335 | 895–1,170 | problems（各原题独立）、p1210 窗口 | **64** 个 `Conjectures.Erdos.P*` | 池里是名人开放问题残留；历史上有 118 个 `Refut*.lean` 模块（含 desk 的 p640 反证合并） |

**square-packing 细账（本站唯一值得逐条看的地方）**

- 已公开：`4.66044275 ≤ s(17) ≤ 4.67553009…`（Bidwell 1998；见 [squaremath n=17](https://squaremath.org/cases/17.html)）。
  平台两个 target：`lower-4661`（无反证 4.661，3,785 分，5 claims）、`upper-46755`（构造 4.6755，3,785 分，2 claims）。
- **9 个 free 全部** `route_parent = L-square-packing-seventeen-lower-4661`，`cut_reason=cuts_closed`
  （不可再切），`imports` 只有 `Conjectures.SquarePacking.SeventeenWeightedBridge4661`。
  其 statement 逐条读完：8 条是 `¬fits 17 (467553/100000)` 的 WLOG 变体
  （`a_i ≥ |b_i|`、0 号块中心在 1/8 基本三角形、中心距 ≥1、或 frontier-gap 形式
  `packing at x1 → 4.67553 ≤ x1`），第 9 条（`14a35`，2,851）是「存在非零 b 的倾斜块」子情形
  （更弱，但恰好是 Bidwell 最优构型所在的硬情形）。由 `fits` 对边长的单调性/父题切分，它们都 ⇒ 父题，
  故被接受为切题。
- 但证明它们等于证明 `s(17) ≥ 4.67553`（8 条直接；`621c` 是 gap 形式，等价于 `(4.661, 4.67553)`
  内无装填，精度要求相同），即把公开下界从 4.66044275 抬 **+0.01509**，且只比
  Bidwell 最优构型低 `9.36e-8`（相对 2e-8）。这是「证明 Bidwell 最优」的精度级，不是「再算一格」。
- 更致命：平台自己的 `weighted-sites-4661-refutation.md` + `SeventeenWeightedSites4661Refute`
  已给出 **4.661 处单点加权证书不存在的机器证明**：560 个合法方块、点深上限
  `8,015,919`、总权 `136,270,632 = 17·8,015,919 + 9`（只差 9 个单位，相对 slack `6.6e-8`），
  并说明该障碍从 4.660 一直延伸到 Bidwell 尺度。也就是说这 9 个 free 所 import 的 bridge
  **在这组参数上没有可用证书**；要证只能换 Guzhou0806 的 compound-charge 一类新几何证明，
  那正是 4.66044 那篇 2026 结果本身要干的事。**结论：这不是「反证/几何证书」型可做任务，
  是把父题抬高到最优性级别的切题（无论动机，效果等同把父题锁到最优性级别）。**

**no-three-in-line 细账**

- 目标 `L-no-three-in-line-density-gain`（4,704，1 claim）：沿无界网格把 3/2 密度提高固定 d。
- 已闭合的对照路线：2-period fold/HJSW 的 `FoldOptimalityAttained` + `HjswFoldUpperBound`
  已核验，恰好给出 `3(p−1)`（= 3/2 密度，不是 >3/2）。另有 `GridUpperBound`（任意 n 的 2n 上界）、
  `PrimeFieldParabola`/`IntegerParabola`（模 p/整数抛物线无三共线）、`CollinearDeletion`
  （删三元组最小点后保基数）、`RepairNetGain`/`SampleConflictBudget`/`TripleSampleIncidence`
  （抽样净增益）等 30 个路线模块可直接拼。
- 25 个 free 分四族：四平移抛物线精确构造（`a16119` 2,732、`4c6195` 2,833、`7d797` 2,790、
  `300ecaf` 2,791、`a170b` 2,738、`522f` 2,693）；二项抽样净增益（`83794` 2,751、`bf2cf` 2,701、
  `cc8204` 2,903、`91dea5` 2,683）；k²/2q 网格（`c0753b` 2,688、`d71cc` 2,687、`5c48f7` 2,725）；
  三色模板（`4315c5` 2,718）。**没有一个是有限可判定任务**：全是对「无界多个素数/边长」的存在性构造。
  其中最接近组合构造的是 `a170b`+`522f` 这一对（每列恰 2 点、每条本原方向线 ≤2 点），
  但 `522f` 逐字就是「每个素数 p 都存在 2p 点的 no-three-in-line 集」——经典 2p 极值猜想本身，
  是否可由 HJSW fold 改造出来需要先查文献；在其上再叠 `a170b` 的插值规避，仍是研究级。

**quadratic-primes 细账**

- 4 个 `Large range`（2,865–2,874，`1bc8`/`35ee`/`52fc`/`8fb6`）逐条读完：都是
  `∀B>20 ∃n>B ∃p | n²+1, p > n^1.32301`（或其 dyadic 变体）——正是主问题本身，cut 只是把
  「小范围 B≤20」拿掉（小范围已证）。不是有限检查。
- 13 个 target（4,269/4,704）是 Levent GRH 路线的自然扩张；红蓝队 517–525 与 red-team 1,273
  是解析估计（Liouville/Möbius 阻尼和、平均筛余项）。143 个 Levent 路线模块说明 **GRH 条件路线
  的机械部分已经写得很厚**，free 的是无条件/硬解析的那一半。

**odd-perfect 细账**

- 15 个全 target：4×1,066 + 11×517；free 为 3×1,066（`finiteness`、`short-order-cap`、`short-order-coverage`）+ 9×517。
- 已证 5 个恰好是「有限种子」：`BlueFiveStartRadicalPrefix`、`RedAForcedSquareExcess`、
  `RedASquareBudgetRoom`、`RedBEulerTopThreeProduct`、`SingleDeficitSeeds`。
- 终点 `L-odd-perfect-finiteness` = 「奇完全数集合有限」；Dickson 只给固定支撑大小的有限性，
  统一版本是开放/半开放问题。free 的 517 也都是 Dickson 型链计数，没有可先算再证的有限子目标。

**erdos 细账**

- live 335（源 433；已被解决/反证/下线的 ~98），free 313，27 claims；64 个 `Conjectures.Erdos.P*`
  已核验（含 `P1122` 是一份 5,000+ 行的**证明**，不是反证）。`Cuts/Refut*.lean` 有 118 个反证模块
  （跨站），desk 的 `p640` 反证已在 2026-12-05 05:30 合并——「读冻结 statement 找形式化 bug」
  这条路有先例，但 p1122/p640 都已不在池中，属于先例而非机会。

---

## 2. 排名表（候选 = free 中最像可做的 12 条）

类型栏：全称/存在；构造/反证/显式数值/研究级。可行性：高/中/低（本节点 = 会 Lean 证书/组合构造/
计算验证、无 16 GB）。

| # | 任务（id 尾号） | 分 | 类型 | 一句话计划 | 可行性 | 缺失机器 / 关键缺口 |
|---|---|---|---|---|---|---|
| 1 | `erdos-p501-v2` | 895 | 全称·审计 | 对冻结 statement 做 1–2 天形式化审计，若找到反例就交 `¬statement` 反证 | 中 | 反例 + `Refuted` 式 <200 行证明；命中率未知（p640 先例） |
| 2 | `erdos-p317-v2` | 900 | 全称·审计 | 同上（单位分数有符号和，形式化改写痕迹重） | 中 | 同上 |
| 3 | `erdos-p695-v2`/`p820-v2` | 900/900 | 全称·审计 | 同上（素数链 / H(n) 形式化） | 中低 | 同上 |
| 4 | `ntil-cut-522f041a` | 2,693 | 存在·构造 | 在 ZMod p 上取两条抛物线图、每列 2 点，用 `PrimeFieldParabola`+`RepeatedResidueDirectionPositive` 排三共线 | 中低 | 对**每个**素数 p 的选点规则=2p 极值构造；先查 HJSW 是否能给出 p×p 版本，3 天试点 |
| 5 | `ntil-cut-a170b430` | 2,738 | 存在·构造 | 同上的父题：加「内列插值高度规避」，用二项式/本原割线步长做 case split | 中低 | 需 4 的选点规则 + 插值规避的组合引理（约 500–1,500 行） |
| 6 | `ntil-cut-300ecafc` | 2,791 | 全称存在·构造 | 取 S 使 `|S| ≥ 2p + #T`；用 `CollinearDeletion` 归约到 2p 极值 | 低 | 仍是 2p 极值猜想；或需显式 p 族 |
| 7 | `ntil-cut-c0753b`/`d71cc` | 2,688/2,687 | 全称存在·构造 | 在 k²×k² 网格给显式族（24k²+15k+16T<16|S|） | 低 | 需 1.5 密度显式族；等价于该站主目标 |
| 8 | `qp-cut-1bc8c252` | 2,874 | 全称存在·研究级 | 用 Levent/筛法给 `P(n²+1)>n^1.32301` 无穷次 | 低 | 无条件大素因子下界（新数学） |
| 9 | `qp-cut-8fb691eb` | 2,872 | 全称存在·研究级 | dyadic 版本同上（x^13231 < p^10000） | 低 | 同上 |
| 10 | `qp-red-team-cofactor-*` | 1,273×2 | 全称·研究级 | 平均筛余项界（大/小 dispersion） | 低 | 解析数论；非证书 |
| 11 | `odd-perfect-short-order-cap` | 1,066 | 全称·研究级 | 对固定阶 D 统一界 short-order targets（Dickson 型） | 低 | 统一 Dickson 定理；无本地基建 |
| 12 | `sp-cut-32a50b/621c7f/8bc7f7/eaba00` | 2,694–2,860 | 全称反证（4.67553） | 换 compound-charge 证书证 `s(17)≥4.67553` | **低（陷阱）** | 单点加权证书已在 4.661 被证否；等于证 Bidwell 最优 |

（`sp`=square-packing，`ntil`=no-three-in-line，`qp`=quadratic-primes。）

---

## 3. Top-3 推荐（含能否现在做 / 缺什么）

### T1（首选「彩票」，止损 5 天）erdos `-v2` 形式化审计（p501-v2 / p317-v2 / p695-v2 / p820-v2）

- 为什么是它：4 条共 3,595 分，都是 `-v2` 重写版（形式化痕迹重、审计最少）；历史上
  `Refut*.lean` 有 118 个、desk 的 p640 反证已合并，说明「冻结 statement 与原文不符」是真实存在的
  得分路径；单条反证通常 <200 行、无大内存，最适合本节点。
- 现在能否做：**不能保证**。需要先做 1–2 天/条的 statement-vs-原文审计；找到反例才有活干。
  p501-v2 的形式化用了 arity-indexed `FirstOrder.Language`，是最可能藏 bug 的一条，优先。
- 骨架（发现反例后）：
  ```lean
  theorem refute : ¬ (⟨frozen statement⟩) := by
    intro h; exact absurd (h ⟨counterexample…⟩) (by norm_num)
  ```
- 缺什么：反例本体 + 与冻结 statement 逐字对齐的否定证明；命中率未知，建议 3 条为一批、5 天止损。

### T2（唯一「构造+有限验证」形状）no-three-in-line `522f`+`a170b`（合计 5,431）

- 为什么是它：44 个任务里只有这一族是「显式选点 + 排共线」的构造型，且站内已有 30 个已核验
  路线模块可拼（`PrimeFieldParabola`、`RepeatedResidueDirectionPositive`、`DetShear/DetSwap`、
  `SecantExchange`、`RowSaturation`），不需要 16 GB，也不需要新分析数论。
- 现在能否做：**不能直接交**。`522f` 的 statement 是「每个素数 p 存在每列 2 点、每条本原方向线
  ≤2 点」的 2p 集；这是 2p 极值猜想，已知只有无穷多 n/小 n 计算，没有全素数证明。若 HJSW 的
  2-period fold 能改造成 p×p（其 `3(p−1)` 版本已核验在 2p×2p），则有路；否则此任务本身开放。
- 1–2 行 Lean 骨架（若选点规则成立）：
  ```lean
  refine ⟨fun x => if x.val < p/2 then (a*x^2+b*x+c₁) else (a*x^2+b*x+c₂), ?_⟩
  -- 每列恰 2 点由 if 分支；三共线用 `PrimeFieldParabola` 的判别式恒等式 + `fin_cases`
  ```
- 缺什么：① 一份「p×p、每列 2 点、整数无三共线」的显式规则（文献/手算，1–3 天）；
  ② 若规则不存在，本任务即 2p 极值猜想，应立即停。**建议只投 3 天试点，不投 2 周。**

### T3（不建议单独投，仅作备选）odd-perfect `order-one-target-cap`（517）

- 形状最轻（目标数 ≤ A 的计数界，可能用「每条 order-one 边 q | a_p+1 且 p≡1 mod q」做单射），
  但站内只有 5 个种子模块、终点是 Dickson 统一版；没有可先算再证的有限子目标。
- 现在能否做：**不能**。缺：Dickson 链计数在 Lean 的形式化（或该 blue-team 路线的原始论文 Lemma），
  估计 ≥2–3 周；收益 517 分，性价比低于 T1/T2。

---

## 4. 值得 / 不值得投入（明确结论）

| 站点 | 结论 | 量化理由 |
|---|---|---|
| **square-packing** | **不值得（0 投入）** | 8 个 free = `s(17) ≥ 4.67553`，`621c` = (4.661,4.67553) 内无装填；比公开下界 4.66044275 高 0.01509、比 Bidwell 最优低 9.36e-8；所 import 的单点加权证书在 4.661 已被自家模块证否（560 方块、总权仅超 9/136,270,623）。这是最优性级新数学；无论原切题者动机，效果是把父题锁死到最优性级别 |
| **no-three-in-line** | **只值 3 天试点（T2）** | 25 个 free 全对无界素数/网格量化；fold 路线已闭合在 3/2，free 是「>3/2」；唯一构造型对 `522f`+`a170b` 仍需 2p 极值构造，未知 |
| **quadratic-primes** | **不值得** | 54 个 free 是 `P(n²+1)>n^1.32301` 无穷次 / GRH 型低频和 / 平均筛余项；167 个 Cert 说明机械证书已用完，剩余是新解析数学 |
| **odd-perfect** | **不值得** | 12 个 free 全是 Dickson 型统一界或终点 finiteness；站内仅 5 个种子模块，无本地基建 |
| **erdos** | **只值 5 天审计彩票（T1）** | 313 个 free 是名人开放问题；唯一现实路径是审计 `-v2` 冻结形式化找反例（p640 先例），命中率未知 |

**总判断：本节点不应把主力从 Goldbach 迁到任何非 Goldbach 分站。** 若必须留一条线，
按 T1（erdos `-v2` 审计，5 天止损）→ T2（no-three-in-line `522f`+`a170b`，3 天试点）的顺序；
square-packing 的 9 个「高分反证题」是本站最贵的陷阱，**不要 claim**。

---

## 附：证据与复现

- Live pool：`python3 tools/goldbach.py tasks --problem {square-packing,no-three-in-line,quadratic-primes,odd-perfect,erdos} --limit 400`
  （本 triage 的原始 JSON 在 `tmp/sites/`，逐条 statement 在 `tmp/sites/api/`、`tmp/sites/api2/`）。
- 4.661 证书否证：`goldbach-proofs/research/problems/square-packing/routes/seventeen-square-frontier/weighted-sites-4661-refutation.md`；
  模块 `lean/Conjectures/SquarePacking/SeventeenWeightedSites4661Refute.lean`；bridge
  `SeventeenWeightedBridge4661.lean`（37 行，纯计数）。
- 公开值：squaremath n=17（4.66044275 ≤ s(17) ≤ 4.67553009）：https://squaremath.org/cases/17.html ；
  Zenodo 4.4465 证书（更弱的旧下界）：https://zenodo.org/records/21422428 。
- no-three-in-line 已核验路线：`FoldOptimalityAttained`、`HjswFoldUpperBound`、`GridUpperBound`、
  `CollinearDeletion`、`RepairNetGain`（均在 `verified-imports.json`；该站 198 个已核验、repo 快照内含 168 个 Cert + 28 个路线模块）。
- 任务分值与 claim 数随快照漂移 ±1；以 2026-12-05T01:00Z 的 `tasks` 输出为准。
