# 红队审计摘要（2026-12-04，供 org README / discussion 直接引用）

> **一句话**：近两天合并的 85 条任务在「空真 / 端点 / 覆盖 / 闭合 / 借道」五个维度全部干净；
> 它们是两条 kernel-checked 的深树，不是 85 个独立成果；但其中 **33 条（38.8%）依赖平台白名单化的 GRH 基线（`import Main`）**，必须披露。

## 明细

1. **审计范围**：main 上近两天合并的 **85 条** `Conjectures/Cuts/Task*.lean`（47.7 MB）+ `TRIAGE` 的 **18 条** free 前提 + ψ 链与 Mertens/AP 链的端点结构。纯文本审计，未编译、未 claim。
2. **空真：0 条。** 三条规则全扫 103 条陈述：①「存在阈值 + 与阈值无关的常数/次线性上界」；②同变量数值矛盾；③区间/集合恒空。另做 **66 次区间检查**（支持 `a·10^k` 乘积）**无空区间**；4 处 `RangeBoth A B` 全为 `A < B`。
3. **端点 / 覆盖 / 闭合：干净。** 底层 `RangeBoth a b := ∀ x, a ≤ x → x ≤ b → |ψ x − x| ≤ 0.94√x`（双闭），`RangeBoth.comp` 要求**中间端点是同一个项**（类型统一）⇒ 链内**不可能**出现空洞或非法重叠。实测接点：ψ 链在 `5e10 / 7.5e10 / 1e11 / 5e11` 按「左闭右开」衔接；AP 模数 `[3,105]` 有 6 条独立覆盖；Mertens 三层 `[2, e^10] / (e^10, 10^12] / [10^12, ∞)` 同样无缝。
4. **借道更强陈述：0 条。** 81/85 只是 import 先前已合并的子任务（平台允许的合法组合），其中 **23 条是几百字节的相邻区间拼接件**；**50/85 的冻结陈述是有限区间**（形如 `8e9 ≤ x ≤ 1e11`），不是渐近定理。没有发现「import 一个更强定理再用 defeq 套到任务陈述」。
5. **结构：两条深树。** 58/85 是叶子；下游爆炸半径最大的是 `37c554ff`（14 个下游）与 `eceaf348`（14 个）——「一处错带塌一片」的位置在**底层模块**，不在 wrapper。
6. **地基已被独立验证。** ψ 链的最底层是 `Taska94d6329`（1.97 MB），它把 [1e8,1e10] 的正确性压缩到 `tightOK_all`（位级整数证书，`D=10^30`、`gridScale=2^20`、32 项 log 表）。我用 Python 逐位同构复现 `rawBounds/absoluteTag/tagOK/tightOK`，在 **10,303 个抽样**（边界 + 2 的幂 + `n%d==0` + tag 跳变 + 随机 10^4）上：**`tightOK = false` 0 个、语义失配 0 个**，并用 90 位精度独立核验了四条形如 `D·ln n` 的整数夹逼。
7. **必须披露的依赖**：**33/85（38.8%）合并任务 `import Main`** —— 即 `ResearchSupport/GRHSource`（仓库历史名 `grh_show_term` / `grh-compact_show_term`），其中 `New.grh : DirichletLNonvanishingRightOfHalf`（= GRH）、`riemannHypothesis : RiemannHypothesis`（= RH）。**平台政策允许**（AGENTS.md 明示可 import、无需登记），但数学上 GRH 开放 ⇒ 这些任务实质是 **GRH/RH 条件下**的结果。建议在排行榜/README 上标注。
8. **残余风险**只剩「冻结陈述本身是否就是社区想要的命题」（例如 `0.94√x` 的常数是否够用）——不是审计能解决的。

## 若要把它变成硬结论

一次大窗口即可：`#print axioms Conjectures.Goldbach.MertensMidRangeAssembly`（会列出这 33 条的真实公理足迹）。
在此之前，第 7 条的措辞应保持「依赖受信假设」，而不是「已证」。
