# 勒让德分站 · 纸面可行性 triage（可达性 / 空真 / 红队）

> 对象：PR #8115 开设的 `legendre` 分站（父题 `L-legendre-endpoint`）。日期 2026-12-05。
> **纯纸面**：未编译 Lean、未 claim、未 submit、未改 `goldbach-proofs` 仓库；只拉 API/raw，证据落盘在 `proofs/atom-hunt/legendre/cache/`。
> 复现见文末「证据索引」；行号以落盘时的 raw 版本为准。

## 0. 先纠正三个与任务书不符的事实（影响预算判断）

1. **分值是 67（列表）/ 69（详情），不是 66。** `goldbach.py tasks` 的 21 条全是 `points: 67`；同日 `/api/task` 全是 `points: 69`。任务书的 66 已过期。
2. **任务书给的 API 路径 404。** `…/goldbach/api/task?lemma=L-legendre-endpoint` → `{"error":"task not found"}`（404）；可用路径带题目前缀：`…/goldbach/problems/legendre/api/task?lemma=<id>`（200）。21 条全按此后缀取回。
3. **23 条里已有 2 条解掉并转成已验证模块**：`L-legendre-red-a-theta-remainder-model`、`L-legendre-red-b-theta-large-moduli` 在 API 里 `proved:true, resolved:true`，对应 `Conjectures.Legendre.RedAThetaRemainderModel`（冻结陈述从 `.lean:962` 起）与 `Conjectures.Legendre.RedBThetaLargeModuli`，均在 `verified-imports` 内。**所以「3 红 A + 5 红 B」现存 2 + 4**，且被解的是看起来最重的 theta 两条：分站的解法是「抽象模型 + 落地」，不是解析攻坚。

## 1. 可达性总表（21 条现存任务）

形态：`∃N∀n` = 最终逐窗界；`cond` = 带前提（RH/GRH/空窗）；`∃w` = 构造型存在。判定五档：可达（陈述级 reuse）/ 缺一条 / 研究级 / 疑似陷阱 / 未判定。**本表 0 条判为「疑似陷阱」**，理由见 §2。

| # | id（去 `L-legendre-`） | 分 | 形态 | 判定 | 一句话理由（依据） | 缺失机器 |
|---|---|---|---|---|---|---|
| 1 | circle-central-gain | 69 | ∃N∀n | 研究级 | 展开后窗内素数的权和 ≈1，积分 ≈ ϑ(窗)（期望 ≈2n）；要 ≥1.5n 即要求平方窗素数质量达期望的 3/4——短区间 PNT 型下界，BHP 只到 x^0.525（开题笔记「文献基线」） | 显式公式 + O(√x) 间隙 |
| 2 | circle-peripheral-loss | 69 | ∃N∀n | 研究级 | 需次弧带符号抵消到 −n；全站无 Vaughan/大筛形式化，`imports=[]`。与 #1 联立即得终点（正交性给总和 = ϑ(窗)） | 次弧抵消 |
| 3 | endpoint | 69 | ∀n∃p | 目标 | 公开猜想；由 8 条 input 链接合成（change-set `links`） | 全部 |
| 4 | liouville-rough2-sign-gap | 69 | ∃N∀n | 研究级 | 等价于 #奇数Ω ≥ \|U\|/16；奇偶问题。归约已备：`LegendreOpening.lean:45 fromRoughTwo` | 粗筛 Liouville 符号和 |
| 5 | liouville-rough3-cubic | 69 | ∃N∀n | 研究级 | 空窗必使 ‖F(ω)‖≥M/2（笔记「精确边界」），任务要严格 <M/2 ⇒ 已蕴含目标，比目标更强 | Kuhn 筛 + 单频抵消 |
| 6 | liouville-rough4-imaginary | 69 | ∃N∀n | 研究级 | `imports=[RoughFifthBridge]` 只给奇偶恒等式模板（`RoughFifthBridge.lean:46`），不给 Im F(i)≥−M/4；归约 `LegendreOpening.lean:77` | A₃≤M/4 型上界 |
| 7 | liouville-rough4-parity | 69 | ∃N∀n | 研究级 | 同上；缺 F(−1)≤M/3。两条经 `fromRoughFour` 才到终点，而该引理还要 `0<card`（现无任务供给） | 符号和上界 + 非空性 |
| 8 | quadratic-split-mass | 69 | GRH→∃N∀n | 研究级 | 站点笔记自述「通用 GRH 剩余类误差不能直接给这个长度的正下界」 | 分裂素数短窗质量 |
| 9 | red-a-exact-divisor-model | 69 | ∃c∃N∀n∃w | **缺一条（重）** | 窗内素数不被任何 d≤(n+1)^{2/5} 整除 ⇒ 精确除数条件与素数质量解耦；显式 w 可行（见 §2 L2），但需「rough 合数 ≥ π(窗)」：真值 2.8 vs 2.0（单位 n/log n），而 s=2.5 的粗下界只有 1.6，不够（差在筛主项常数） | 筛主项（s=2.5） |
| 10 | red-a-major-arc-model | 69 | ∃K∃N∀n∃w | 未判定 | \|t\|≤n^{−3/2}、支撑宽 10n ⇒ 弧约束被 q=1 的 0/1 阶矩自动满足（相位涨落 O(n^{−1/2})，按 Σ|d|≈4n 估 K≈3×10³）；真难点是逐 (q,r) 矩匹配 + 箱约束 | 矩匹配可行性引理 |
| 11 | red-b-circle-band-loss | 69 | 空窗→ | 真但极难 | 前件「窗内无素数」；若猜想真则空真，且无已知实例可证伪 | Fejér 尾泄漏 |
| 12 | red-b-rh-exception-count | 69 | RH→∃C | 真但极难 | 要把 Selberg 的 O(log²M) 压到 O(log M)（开题笔记）；无空窗时左侧恒 0 | 零点相位/例外计数 |
| 13 | red-b-rough-factor-2 | 69 | 空窗→∃c | 真但极难 | 空窗前提下逼出定量中段半素数；需 Kuhn 下界 + 分布估计，非初等；常数未核 | 空窗结构 + 上筛 |
| 14 | red-b-rough-factor-3 | 69 | 空窗→∃c | 真但极难 | 同上，Ω=3 版 | 同上 |
| 15 | rh-central-zero-band | 69 | RH→∃N∀n | 研究级 | 库只有零点和 O(log n) 绝对界（笔记「相邻平方上的显式公式」），需带符号中段 ≤1/2 | 带符号零点带 |
| 16 | rh-upper-zero-band | 69 | RH→∃N∀n | 研究级 | 同上，上带 ≤1/4 | 同上 |
| 17 | richert-large-factor-cap | 69 | ∃N∀n | 缺一条（重） | 经典 Selberg 上筛 + 商区间计数；verified 里 0 个筛模块，Migrated 的 29,621 行不可 import | 上界筛 |
| 18 | richert-small-factor-cap | 69 | ∃N∀n | 缺一条（重） | 同上（3n/(8 log n)）；与 #17 合计 10n/8 log n，与 floor 的 4n/3 差 1/12（数值不矛盾） | 上界筛 |
| 19 | richert-weight-floor | 69 | ∃N∀n | 缺一条（重） | Richert 权主项 W≥4n/(3log n) 是标准筛计算，但 Kuhn/Richert **零形式化**（verified 名含 Kuhn/Richert = 0） | 权重主项 |
| 20 | rough-two-almost-primes | 69 | ∃c∀n≥10¹⁵ | 研究级 | Chen 型逐窗定量下界；10¹⁵ 是硬编码全称阈值，须有效化 | 定量 Chen |
| 21 | theta-three-cutoff-deficit | 69 | ∃δ∃N∀n | 研究级 | 冻结式 `−D_nR ≤ (1−δ)h/φ` 与笔记充分条件一致：空窗时 −D_nR=h/φ−V_n 会破坏它（δ 是 RHS 系数，不是 LHS 缩放，初读易误判）；难在三截点联合余项 | Rallis/三截点联合估计 |

**「陈述级 reuse」= 0 条。** 三条可复核的检索：
(i) `verified-imports`（2026-12-05，6,689 条）**全部是 `Conjectures.*`**；名含 `Campbell/Richert/Kuhn` = 0，`Liouville` = 8，`Legendre` = 3（其中 2 条即已解 red-theta）。
(ii) 本地 6,425 个模块与 verified 交集 6,381；按「窗 = `Finset.Ioc (n^2) (n^2+2n)`」检索，**0 条陈述命中**（仅 2 处证明步骤的 ring 恒等式 `(n+1)^2=n^2+2n+1`，属 QuadraticPrimes 的 n²+1 题）。
(iii) 308 个本地缺失的 verified 模块中，与本题相关的只有上面 2 条 `Conjectures.Legendre.*`；`RedAThetaRemainderModel.lean:962` 的落盘陈述就是已解那条 red-A，不是现存 21 条中任何一条。

## 2. 空真 / loophole 扫描（R1 / R2 / R3）

**严格命中 0 处。** 逐条按 R1（存在阈值+常数上界使假设空）、R2（数值矛盾）、R3（区间/集合恒空）扫完 21 条：

- **R1：0。** 21 条的常数都在 ∀ 之外、阈值 ∃ 之内，没有「取常数上界即可让前件恒假」的写法。4 处近似但**不**计为命中：
  - L2 `red-a-exact-divisor-model`：c 可任意小，且精确除数条件与素数质量解耦（d≤(n+1)^{2/5} 不整除窗内素数）——这是**设计意图被绕过**，不是空真；该题反而因此可构造。
  - L3 `red-b-*` 三条蕴含式：前件「窗内无素数」；若猜想真则三者空真。它们不可被有限搜索否证，但也无法平凡证出（要证前件不可能 = 证猜想）。
  - L4 `red-b-rh-exception-count`：无空窗时右侧计数恒 0，命题无判别力；但左侧是真计数，不是恒假前件。
  - L5 `red-a-major-arc-model`：K 为固定常数，但 \|t\|≤n^{−3/2} 让弧约束近似免费（Taylor 二阶项 ≈288π²）——宣称的「复近似」难度低于字面，真难点在矩匹配。
- **R2：0。** 复核三组预算：Richert `4/3−(3/8+7/8)=1/12>0`；Liouville `1−1/3−2·(1/4)=1/6>0`（与 `LegendreOpening.lean:77` 系数一致）；圆法 `3n/2−n=n/2>0`。
- **R3：0。** 所有 `Ioc (n^2) (n^2+2n)` 对 n≥1 非空；`U`/`R` 的筛条件在 n≥N 都有成员。反向的一个好设计：`liouville-rough3-cubic` 若 `U` 空则 `0<0` 为假——它是**反空真**的。

结论：上一轮审计的失败模式在本站**没有复现**；theta 那条初看像 δ 缩放错误，核对原文是 `−delta (R …) n`（对 `D_nR` 取负），不是 `−δ·D_nR`。

## 3. 红队 8 条：故意为假/可证伪 vs 真但极难

| id | 状态 | 判断 | 一句话依据 |
|---|---|---|---|
| red-a-exact-divisor-model | 未解 | **真、可构造**（设计意图被绕过，§2 L2） | 显式 w：合数取 1、素数取 0、π(窗) 个 n^{2/5}-rough 合数取 2；只差该计数（粗筛下界不够，见 §1 #9） |
| red-a-major-arc-model | 未解 | **未判定，倾向真** | 弧条件由 0/1 阶矩自动满足；剩下有限维矩匹配，可用 Farkas/流论证。若为假须给不可行证书 |
| red-a-theta-remainder-model | **已证** | 真 | API `proved:true`；`RedAThetaRemainderModel.lean:962`：0≤w≤2、无界多窗取 0、每固定 (q,d) 余项 O(x^{−3/4})（Dirichlet GRH 下） |
| red-b-circle-band-loss | 未解 | 真但极难（条件式） | 前件空窗；总量由正交性为 0，需定位 ≥n 的 Fejér 尺度亏损，无已知实例 |
| red-b-rh-exception-count | 未解 | 真但极难（条件式） | RH 下把 Selberg O(log²M) 改进到 O(log M)；本质是「例外空窗计数」，与猜想同向 |
| red-b-rough-factor-2 | 未解 | 真但极难（条件式） | 空窗前提出定量中段半素数；需 Kuhn 下界 + 短区间分布；常数/真假未核 |
| red-b-rough-factor-3 | 未解 | 真但极难（条件式） | 同上，Ω=3 |
| red-b-theta-large-moduli | **已证** | 真 | API `proved:true`；`Conjectures.Legendre.RedBThetaLargeModuli` 在 verified 列表 |

**没有一条是「故意为假」**：8 条中 2 条已被证明，2 条（exact-divisor、major-arc）是「存在模型」型、可由构造证真，4 条 red-B 是空窗条件下的形状约束——若为假就等于给出勒让德反例。真正「可证伪」的只是 red-B 类条件句，而证伪它需要先找到反例，等于解猜想。

## 4. top-3 若现在要投（诚实版：没有能直接投的；按可启动性排序）

1. **`red-a-exact-divisor-model`（69 分，构造最具体）**：正文约 30 行（`w = 1` 合数 / `0` 素数 / `2` 于 π(窗) 个 n^{2/5}-rough 合数），但要用到 `#(rough 合数) ≥ π(窗)`（等价 `#(rough 总数) ≥ 2π(窗)`：真值 ≈2.8 vs 2.0，余量 1.4×；而 s=2.5 的**粗**下界只有 ≈1.6n/log n，不够），须上到筛主项。也就是说它与 #17–#19 共享同一块缺失机器 `LinearSieve/Kuhn`（Migrated 29,621 行，不可 import，只能剪进 ≤2MiB 单文件）。**风险**：剪闭包是主要工作量，并非 30 行能收尾。
2. **`red-a-major-arc-model`（69 分）**：先做纸面可行性（2·Σ_{q≤log²n} q 个矩约束 vs 8n 个自由度，验证非负箱有解），再形式化。**未判定**，别先写 Lean。
3. **没有第 3 条。** 若必须凑数，`liouville-rough4-parity` 是唯一「归约已写好」的蓝题（`LegendreOpening.lean:77-108`），但缺的是奇偶问题的单条不等式，成功概率低，不如把预算押在 1、2 和筛库移植上。

## 5. 本分站整体是否值得投

**结论：作为刷分/近期交付目标，不值得；作为研究项目，只值得投「red-A 构造 + 筛库移植」这一条线。**

- 21 条现存任务里 **0 条**能由已验证模块直接/简单组合得到；8 条蓝队 input 链接（6 个主题：RH 带、GRH 分裂质量、圆法、Richert、Chen、Liouville）全部超出当前库且相互独立——这不是「补几条引理」的分站，而是六线并行的研究纲领。
- 两条红 theta 已被解（41KB + 模型模块）；剩下 2 条 red-A 是**最具体**的路径，但它们在 change-set 里是 `exploration` 链接，**不进父题的 input 依赖**：拿分 ≠ 推进猜想。
- 最高杠杆的单点投入是**把 Migrated 的 Kuhn/Richert/线性筛移植成可导入的 `Conjectures.*` 模块**：一次给 #17/#18/#19/#9/#6/#7 提供形式化前提（约 6×69 分），并让 #4 的「纸面已证」部分落地。它**不解决**这些题的真实常数（本轮未复核预算常数是否成立，标未判定）。
- 平台侧建议：先确认 L2 的设计意图（该 red-A 题按上述构造可被 30 行绕过），再决定是否为它投入移植；否则可能花大力气只证明一条「检验不到筛法输入」的模型题。

## 证据索引（逐条可复核）

- 任务列表：`WS=/home/yanshiqwq/.dsh/storages/session-workspaces/20261130-101938-59fd; cd $WS/goldbach-proofs && XDG_CACHE_HOME=$PWD/../.xdg/cache XDG_STATE_HOME=$PWD/../.xdg/state python3 tools/goldbach.py tasks --problem legendre --limit 100` → `cache/tasks-list.json`（21 条，`points:67`）。
- 任务详情：`https://www.movan.tech/goldbach/problems/legendre/api/task?lemma=<id>` → `cache/<id>.json`（`points:69`；含 `statement/imports/route_id/brief`）。无 `/problems/legendre` 前缀返回 404。
- 开题审核：`…/main/research/notes/legendre-opening.md`（`cache/opening.md`）。
- 设计笔记：`…/main/research/%E5%8B%92%E8%AE%A9%E5%BE%B7%E7%8C%9C%E6%83%B3.md`（`cache/research__勒让德猜想.md`，394 行；§「相邻平方上的显式公式」「三个截点」「Liouville 主线」「红队 B」）。
- 归约参考：`…/main/research/reference-proofs/LegendreOpening.lean`（`cache/LegendreOpening.lean`）：`fromRoughTwo` :45、`fromRoughFour` :77、`fromFiniteAndTail` :109。
- 已验证清单：`https://www.movan.tech/goldbach/verified-imports.json` → `cache/verified-imports-movan.json`（6,689 条，全部 `Conjectures.*`；与本地 6,425 模块交集 6,381）。
- 已解两条：API `proved:true`；`cache/lean_Conjectures_Legendre_RedAThetaRemainderModel.lean:962` 与 `Conjectures.Legendre.RedBThetaLargeModuli`。
- 变更集：`…/main/research/change-sets/legendre-opening.json`（`cache/research__change-sets__legendre-opening.json`）：22 条任务 + `links`（8 条 input、8 条 exploration）。
