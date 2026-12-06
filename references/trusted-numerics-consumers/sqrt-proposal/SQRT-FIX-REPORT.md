# SQRT-FIX 报告：27 条 AP-ψ/θ 消费者的本机编译修复

日期：2026-12-06（Asia/Shanghai）
执行：子代理 `sqrt-fix`。**未 claim、未 submit、未修改 `goldbach-proofs` 受跟踪文件**（只改了仓库外的消费者文件；仓库内只新增未跟踪的 `Scratch/` 草稿）。

---

## 0. 结论（先看这段）

| 指标 | 数量 |
|---|---|
| 消费者文件总数 | **27** |
| 最终编译通过（EXIT=0） | **20** |
| 本轮新修复 | **1**（`Task6d0e85b5f6b7095cf41985dc`） |
| 基线已通过 | **19** |
| 无法用现有受信包关闭（已记录原因并跳过） | **7** |

**基线勘误**：交接信息里的「11 过 / 16 败」不是按文件计的。批量编译日志 `.cache/r14/sqrtall3.log` 里是
**16 个 error，分布在 8 个文件**（其中 6 个文件各 2 个 error、1 个文件 3 个、1 个文件 1 个），
其余 **19 个文件基线就通过**。本轮修复 1 个后，剩 **13 个 error / 7 个文件**。

**关键发现**：剩余 7 个不是 `omega`/cast 机械问题，而是**草案公理覆盖不到的范围**：
`ApPsiBmorSqrt` 的公理只对 `x ≤ 10^13` 成立，而 6 个 prime-log 任务要求
`x ∈ [10^12, 10^19]` 或 `x ≥ 10^12`（无上界）、1 个 θ 任务要求 `x ≥ 10^12`（无上界）。
它们属于平台自己的 **analytic-tail（零自由区解析尾界）** 研究任务族
（`L-goldbach-cut-d429e7b2…`：*"analytic tail from a zero-free region"*），
本地无已验证模块、也不被 BMOBR Thm 1.1 蕴含（常数 840 vs 3360，见 §3）。
要把它们「修到编译通过」只能把目标本身公理化，属于禁止的取巧，故不做。

---

## 1. 环境与编译方式

- 工作区：`/home/yanshiqwq/.dsh/storages/session-workspaces/20261130-101938-59fd`
- clone：`$WS/goldbach-proofs`（`.lake` 缓存，Lean 4.36）
- 受信包（未改动）：`goldbach-proofs/lean/ResearchSupport/Numerics/ApPsiBmorSqrt.lean`
- 单文件命令（逐文件回执用同一条）：

```bash
cd $WS/goldbach-proofs/lean
export GOLDBACH_REAL_LAKE=/usr/local/lean4-v4.36.0/bin/lake
flock -w 600 $WS/.locks/heavy.lock $GOLDBACH_REAL_LAKE env lean --tstack=400000 <file>.lean
```

- 批量命令（同一锁、顺序执行）：

```bash
flock -w 600 $WS/.locks/heavy.lock $GOLDBACH_REAL_LAKE env lean --tstack=400000 Scratch/sqrt_all.lean
```

- 单文件墙钟 **58.8–66.4 s**（27 个逐文件回执见 §5）、峰值远低于 8 GB；全程串行，无并发编译。

---

## 2. 失败 → 修复对照（基线 8 个失败文件）

| # | 文件 | 基线 error（sqrtall3.log 行） | 根因 | 本轮处理 |
|---|---|---|---|---|
| 1 | `Task2db5449c8e0e07916013943a.lean` | 94 (linarith), 98 (linarith) | 语句 `x3 ≤ 10^19`，但公理要 `x3 ≤ 10^13`；`hxhi` 不可能成立 | 跳过（§3.1） |
| 2 | `Task4791bc7b846a11d507c88136.lean` | 124 (omega), 129 (linarith) | 语句只有 `x3 ≥ 10^12`（无上界）；`x3 ≤ 10^13` 不可证 | 跳过（§3.1） |
| 3 | `Task526c9b49614d44d25300ea64.lean` | 139 (omega), 144 (linarith) | 同上（无上界） | 跳过（§3.1） |
| 4 | `Task69c32d27a631ecd4a4cd9d69.lean` | 179 (`introN` failed) | 语句只有 `x1` 一个 binder，模板却 `intro x1 x2 x3`；即使改对，θ 的 `x≥10^12` 全局界也需解析尾界 | 跳过（§3.2） |
| 5 | `Task6d0e85b5f6b7095cf41985dc.lean` | 192 (unsolved), 195/196 (parse) | 语句类型里有 `have x1`/`have x2` **let-binders**，模板 `intro x1 x2 x3` 把 let 与 ∀-binder 混在一起，变量整体错位 | **已修复（§4）** |
| 6 | `Taskc4b890f21e270377cc5fb15f.lean` | 346 (linarith), 350 (linarith) | 同 #1（`x3 ≤ 10^19` vs 公理 `≤10^13`） | 跳过（§3.1） |
| 7 | `Taskccc77366a7738e33fe14f95c.lean` | 376 (omega), 381 (linarith) | 同 #2（无上界，`x3 ≤ 10^13` 不可证） | 跳过（§3.1） |
| 8 | `Taskdb224990207d55f40b279c8c.lean` | 391 (omega), 396 (linarith) | 同 #2（无上界） | 跳过（§3.1） |

其余 19 个文件基线即通过，未改动：

`Task08dc0… / Task16ec3… / Task2151d… / Task26840… / Task2ad0e… / Task3682c… / Task64287… / Task64ceb… / Task6f9c9… / Task7aebf… / Task8030a… / Task8a134… / Task9b915… / Task9c9f2… / Taska27ac… / Taska31d1… / Taskc83fc… / Taskdc28c… / Taskf260a…`

---

## 3. 剩余 7 个为什么不能用现有受信包修（量化）

### 3.1 六个 prime-log（θ(x;q,a)，RHS = `x/(3360 log x) − (log4·√x + 2x^(1/3)log x)`）

涉及：`2db5449 / 4791bc / 526c9b / c4b890 / ccc77366 / db22499`。

1. **草案公理范围不够**：`bmobr_thm1_9_blanket` 的假设是
   `1 ≤ x ∧ x ≤ (10:ℝ)^13`（BMOBR Thm 1.9 的忠实弱化，因 `x₂(q) ≥ 10^13`）。
   这 6 条的任务区间是 `[10^12, 10^19]` 或 `[10^12, ∞)`；`x > 10^13` 的部分**没有任何输入**。
   模板里 `have hxhi : x ≤ 10^13`（`omega`/`norm_num`）在这些区间上是**假命题**，所以
   错误不是 cast 写法，而是区间本身。
2. **退路 BMOBR Thm 1.1 也弱 4 倍**：本地已构建的另一条受信输入
   `ResearchSupport/Numerics/ApPsiBmor.lean : bmobr_thm1_1_blanket` 给
   `|ψ(x;q,a) − x/φ(q)| < x/(840 log x)`（`x ≥ 8·10^9`）。
   任务主项是 `x/(3360 log x)`，逐点比值：

   | x | 任务 RHS 主项 `x/(3360 log x)` | Thm 1.1 `x/(840 log x)` | 差距 |
   |---|---|---|---|
   | 1e13 | 9.375e7 | 3.977e8 | 4.24× |
   | 1e14 | 9.064e8 | 3.693e9 | 4.07× |
   | 1e19 | 6.802e13 | 2.721e14 | 4.00× |

   而且任务 RHS 还**减去** `log4√x + 2x^(1/3)log x`（prime-power 修正），比主项更紧。
   所以从 Thm 1.1 推不出来。
3. **平台自己也把它列为 open research**：尾段的精确来源是
   `L-goldbach-cut-d429e7b2…`（*"Tail: for n >= 1e12 … analytic tail from a zero-free region"*，
   本地池快照：open、已有他人 1 claim）。`verified-imports.json` 里只有 `[8·10^9, 10^10]`
   的有限证书（`Task6fbd0269…`），**没有 `x ≥ 10^12` 的已验证模块**；本仓库也没有可 import 的
   1/3360 定理。
4. 结论：只有把「analytic tail / 1-3360 θ 界」本身作为新受信输入（或真正形式化零自由区尾界）
   才能继续；这把目标本身公理化，属于禁止的取巧，故按约定跳过。

### 3.2 `Task69c32d27a631ecd4a4cd9d69`（θ(x) 对 x，RHS `x/(8400 log x) − (…)`，`x ≥ 10^12` 无上界）

- 语句只有一个 binder（`∀ (x1 : ℕ)`），生成模板的 `intro x1 x2 x3` 直接失败（error 179）。
- 但即使把 intro 修对，仍需 **q=1 的 θ 全局误差界**：`x ≥ 10^12` 无上界。
  - `ButheTable1`（已构建）只覆盖 `t ∈ [10^10, 1.024·10^19]`，且它给的是 **ψ 的 0.94√x**，
    不是 θ；`x > 1.024e19` 无输入。
  - 即使只看 `x=1e12`：任务 RHS = 2.3695e6；`0.94√x + Chebyshev 粗修正`
    (`log4√x + 2x^(1/3)logx` ≈ 1.9389e6) = 2.88e6 > 2.37e6，**粗界已经不成立**，
    需要明显更精细的 prime-power 修正/解析尾界。
- 结论：同 §3.1，属 analytic-tail 研究任务，跳过。

### 3.3 精确的缺口（仅供参考；**不建议**把它公理化）

这 7 条等价于下面这条「θ 尾部」输入（6 个 prime-log 任务只差 `hq` 的合取形式）：

```lean
axiom bmobr_theta_tail_1_3360 (q a : ℕ) (x : ℝ)
    (hq3 : 3 ≤ q) (hq105 : q ≤ 105) (ha : a.Coprime q)
    (hx : (10 : ℝ) ^ (12 : ℕ) ≤ x) :
    |(∑ p ∈ (Finset.range (Nat.floor x + 1)).filter
          (fun p => p % q = a % q ∧ Nat.Prime p), Real.log (p : ℝ))
        - x / (q.totient : ℝ)| ≤
      x / (3360 * Real.log x)
        - (Real.log 4 * Real.sqrt x + 2 * x ^ (1/3 : ℝ) * Real.log x)
```

它比 BMOBR Thm 1.1（`x/(840 log x)`）强 ~4 倍；也比论文逐 q 的 `c_θ(q)`/`c_ψ(q)` 常数强：
`1/3360 = 2.976e-4`，而 `data/bmor/q105_full.tsv` 里 `c_θ ∈ [3.716e-4, 9.73e-4]`、
`c_ψ ∈ [3.665e-4, 9.591e-4]` —— **最有利的 q 也还差 1.23×，最坏 q 差 3.2×**；
且任务逐项再减去 prime-power 修正（更紧）。
它正是平台 `L-goldbach-cut-d429e7b2…` 一类「零自由区解析尾界」研究任务的强化版。
把它当公理 = 把 6 条目标本身公理化，属于禁止的取巧，所以本报告只记录、不落地。

---

## 4. `Task6d0e85b5f6b7095cf41985dc` 修复细节（唯一本轮修复）

语句类型是：

```lean
have x1 : ℕ → ℕ → ℕ → ℝ := …; have x2 : ℕ → ℝ := …;
∀ (x3 x4 x5 : ℕ), … → ↑(Min.min (x5+10000) 10^12) / ↑x3.totient − x2 x5 ≤ x1 x3 x4 x5
```

**坑**：`have x1`/`have x2` 在类型里是 **let-binders**；`intro` 会先把它们 intro 成局部定义，
再 intro `∀` binder。原模板 `intro x1 x2 x3` 恰好把两个 let 和第一个 Nat 变量吃掉，
后续 `x3.totient` 里 `x3` 就成了函数类型（原日志里的 invalid field 错误）。

**修法**：
1. `intro f1 f2 x3 x4 x5 h3 h105 hlt hcop h10 h12 hdiv`（显式先把两个 let 和三个 Nat 都 intro）；
2. `change` 成完全展开的目标（消掉 let）；
3. 对 `x5` 用草案公理（`x5 ≤ 10^12 ≤ 10^13`）：`|ψAP(x5;x3,x4) − x5/φ(x3)| ≤ 1.745√x5`；
4. 只需 `min(x5+10000, 1e12) ≤ x5+10000`、`φ(x3) ≥ 1`、`x5 ≥ 1e10`：
   `10000/φ ≤ 10000 ≤ 2.255·10^5 ≤ 2.255√x5 + log x5`，`nlinarith` 收尾；
5. `le_trans` 串起来。

**结果**：单文件 `EXIT=0`，66.4 s（逐文件回执；草稿 `Scratch/t6d0.lean` 首次 71 s）；语句与 `sqrt-proposal/` 里的原文件
**逐字一致**（`theorem … := by` 之前完全相同）。批量复验也通过。

---

## 5. 逐文件编译回执

命令见 §1；表中 `EXIT` 为单文件 `lean` 退出码，`墙钟` 含 Mathlib import（~60 s）。
批量回执：`Scratch/sqrt_all.lean` = **20/27 通过，EXIT=1，85 s，13 error / 7 文件**
（`.cache/r14/sqrtall5.log`）。

| # | 文件 | EXIT | 墙钟(s) | errors | 判定 |
|---|---|---|---|---|---|
| 1 | `Task08dc0ebd61425ffb63ee7960` | 0 | 59.7 | 0 | ✅ PASS |
| 2 | `Task16ec3bc8cc0ddc2407f91184` | 0 | 63.0 | 0 | ✅ PASS |
| 3 | `Task2151d33a3e5e4c787ae85cb5` | 0 | 61.6 | 0 | ✅ PASS |
| 4 | `Task26840b973b7c51913003379e` | 0 | 62.7 | 0 | ✅ PASS |
| 5 | `Task2ad0eab4fc1ead57a1ac07f4` | 0 | 62.3 | 0 | ✅ PASS |
| 6 | `Task2db5449c8e0e07916013943a` | 1 | 63.1 | 2 | ❌ BLOCKED §3.1 |
| 7 | `Task3682c2ccd12c2f4d70ac58f2` | 0 | 62.4 | 0 | ✅ PASS |
| 8 | `Task4791bc7b846a11d507c88136` | 1 | 61.9 | 2 | ❌ BLOCKED §3.1 |
| 9 | `Task526c9b49614d44d25300ea64` | 1 | 62.0 | 2 | ❌ BLOCKED §3.1 |
| 10 | `Task64287feb30ec46d7666da762` | 0 | 62.4 | 0 | ✅ PASS |
| 11 | `Task64cebb2d287231209660deaf` | 0 | 63.4 | 0 | ✅ PASS |
| 12 | `Task69c32d27a631ecd4a4cd9d69` | 1 | 58.8 | 1 | ❌ BLOCKED §3.2 |
| 13 | `Task6d0e85b5f6b7095cf41985dc` | 0 | 66.4 | 0 | ✅ PASS |
| 14 | `Task6f9c96a742cea02671ada649` | 0 | 61.5 | 0 | ✅ PASS |
| 15 | `Task7aebf8488cf942446345e284` | 0 | 62.3 | 0 | ✅ PASS |
| 16 | `Task8030a3c624ef513b4b697704` | 0 | 61.8 | 0 | ✅ PASS |
| 17 | `Task8a134f5e610b68feac708f69` | 0 | 61.3 | 0 | ✅ PASS |
| 18 | `Task9b9154c5f9898ffb2a0bcc2e` | 0 | 60.6 | 0 | ✅ PASS |
| 19 | `Task9c9f2f882b71191f050e3723` | 0 | 61.2 | 0 | ✅ PASS |
| 20 | `Taska27ac046d59fdce26986bd25` | 0 | 64.2 | 0 | ✅ PASS |
| 21 | `Taska31d1c027f364c492c7a3a4d` | 0 | 61.9 | 0 | ✅ PASS |
| 22 | `Taskc4b890f21e270377cc5fb15f` | 1 | 60.8 | 2 | ❌ BLOCKED §3.1 |
| 23 | `Taskc83fcd7a65be97e2bbaf87e7` | 0 | 61.0 | 0 | ✅ PASS |
| 24 | `Taskccc77366a7738e33fe14f95c` | 1 | 60.3 | 2 | ❌ BLOCKED §3.1 |
| 25 | `Taskdb224990207d55f40b279c8c` | 1 | 62.1 | 2 | ❌ BLOCKED §3.1 |
| 26 | `Taskdc28c3d4c3ae7427b0133676` | 0 | 61.7 | 0 | ✅ PASS |
| 27 | `Taskf260ade737cb9fa6fb30d473` | 0 | 62.6 | 0 | ✅ PASS |

合计 27 个文件，串行编译总墙钟 **1673 s**；通过 20/27。

---

## 6. 产物与边界

- 修改的消费者文件（仓库外）：`proofs/atom-hunt/trusted-consumers/sqrt_files3/Task6d0e85b5f6b7095cf41985dc.lean`（只换证明体，语句逐字不变）。
- 批量文件：`goldbach-proofs/lean/Scratch/sqrt_all.lean`（由 27 个消费者重新生成，与文件同步）。
- 日志：`.cache/r14/sqrtall5.log`（批量）、`.cache/r14/perfile.tsv` + `.cache/r14/perfile-logs/*.log`（逐文件）。
- 未 claim、未 submit；`goldbach-proofs` 的受跟踪文件零改动（`git status` 只显示原有未跟踪文件 + 本轮 `Scratch/` 草稿）。
- 建议：把 7 条从本受信包的「可解锁」清单里剔除（或等 `L-goldbach-cut-d429e7b2…` 的 analytic-tail
  输入落地后再做）；其余 **20 条在草案合并后即可 claim/submit**。
