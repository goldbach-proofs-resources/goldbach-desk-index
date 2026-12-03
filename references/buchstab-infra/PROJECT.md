# PROJECT — 二维 Buchstab 渐近（u = 3），用于闭合 `HP2`

> 领队写于 2026-12-03 13:10。这是**项目章程**（里程碑、验收标准、协作与仲裁规则）。
> 详细的工时分解见 `expert-p2` 的 `WORKORDER-2dbuchstab.md`（待交）。

## 0. 为什么只有这一条路

三维独立汇合（`tri-farey` 纸面 / `expert-f2` 的 β₂ 闸门 / `expert-p2` 的机检等价）证明：

- `HP2` ⟺ `sift n (cut n 3) ≳ mainTerm n (cut n 3)`，即 **κ = 2、`s = 3` 的下界筛**；
- 初等下界筛在 `s = 3` 处常数恰为 **0**（`β₂ ≈ 4.27 > 3`）；
- 「只要上界」是错觉：`Σ = sift z₀ − sift z` 是**差**，转过去就是下界要求；
- 允许的聚合超额是 `+M(z)/18 = 5.56%·M(z)`，而经典上界筛在最顶一层（`p ∈ (z^{1/2}, z]`，质量 `0.235·M(z)`）
  的损失约 `0.5·M(z)` —— 差 20–30 倍且 **scale-invariant**。

⇒ 要闭合只能建**真正的二维 Buchstab 渐近**（`u = 3` 处精度优于 5%）。

## 1. 目标陈述（唯一验收标准）

最终要交的是一条**可编译、无 sorry、无新增公理**的定理，形态与 `farey_assemble.lean` 的 `hP2` 逐字一致：

```lean
theorem hP2_proved :
    ∀ (n : ℕ), 64 ≤ n → ∀ z₀ : ℕ, 1 ≤ z₀ → z₀ ≤ FareyBrun.cut n 3 →
      ((∑ p ∈ (FareyBrun.good n (FareyBrun.cut n 3)) \ (FareyBrun.good n z₀),
        2 * FareyBrun.hitLeft n p : ℕ) : ℝ)
        ≤ FareyBrun.mainTerm n z₀ - FareyBrun.mainTerm n (FareyBrun.cut n 3)
```

只要它 exit=0，`task_of_uniform_budget hP2_proved` 立即给出冻结任务本身（1,912 分），
其父题 2,772 分随之闭合。**中间里程碑不结题，但每一个都必须是可复用的已验证模块。**

## 2. 里程碑（每个都要 exit=0 才算数）

| # | 交付 | 数学内容 | 粗估行数 | 现状 |
|---|---|---|---|---|
| M0 | 分解与装配 | `sift_add_buchstab`、`hitExact = 2·hitLeft`、`farey_assemble`、`farey_task` | ~730 | **已完成**（三份 exit=0，`farey_task` 待编） |
| M1 | 乘积/比值机器 | `prod_two_eq`、指数夹逼、级比形式 | ~400 | **已完成**（`buch_g2a/g2c/g2d`） |
| M2 | 一维粗数计数（显式误差） | `#{v ≤ X : minFac(v) > p} = X·∏_{q<p}(1−1/q) + 误差` | 600–1200 | 未开始（`GoldbachMertensSource` 有精确恒等式可依） |
| M3 | 逐层上界（`s_p ≳ 2.5` 区） | `2·hitLeft(p) ≤ layerMain(p)·(1+ε)`，此处初等筛足够 | 800–1600 | 未开始 |
| M4 | 顶部区（`s_p ≲ 2`、`p ∈ (z^{1/2}, z]`） | **本项目的真正难点**：需要 Buchstab 函数渐近（`ω`/`ω₂` 的泛函方程） | 1500–3500 | 未开始 |
| M5 | 求和与聚合 | 逐层误差求和 ≤ `M(z)/18`；接回 `hP2_proved` | 600–1200 | 未开始 |
| M6 | 对桩与交付 | `task_of_uniform_budget` + 核验 + claim/submit | ~100 | 骨架已在（M0） |

**M4 是风险的全部**：M2/M3/M5 是"费力但确定"，M4 是"可能做不出来"。
建议顺序：M2 → M3 → M5（用假设形式的 M4 先把装配闭合）→ M4。
这样即使 M4 失败，我们手里也有 `M4 假设 ⇒ 任务` 的机检文件，以及 M2/M3/M5 的可复用模块。

## 3. 协作与仲裁（沿用本会话已生效的规则）

- **目录**：`expert-p2` → `h_p2/`；`expert-f2` → `dev/`、`STATUS.md`、装配文件；`expert-buch` → `h_mertens/`。互不越界。
- **编译**：全机同一时刻只 1 个 Lean。门槛 `available ≥ 5000 MB` 且 `pgrep -ax lean/lake` 双空；
  **启动前必须向领队报「文件 / 行数 / 预计峰值」，领队回"开窗口"才可启动**（我单点仲裁）。
- **声明清单闸**：每次编译前跑 `audit_decls.py --old <上一版> --new <本版>`，任何声明消失默认 FAIL。
- **不许**：`sorry`/`axiom`/`admit` 进交付文件；改弱陈述；用占位定理冒充进度。
- **撞墙**：写 `PROBLEM.md`（精确卡点 + 量化 + 可证的替代），继续别的块，**不许空转**。
- **止损线**：若 M4 在**开工后 3 个工作日**仍无"能证的最小形态"，则收束为「假设 M4 ⇒ 任务」的机检归约，
  把 M2/M3/M5 作为公开资产交付，并如实记录卡点。**不允许无限期投入**。

## 4. 已有的脚手架（不要重造）

| 模块 | 提供 |
|---|---|
| `Scratch.buchstab_infra`（577 行，exit=0） | `sift_add_buchstab`（加法主形态）、`hitExact = 2·hitLeft`、`mem_hitLeft_mul_iff`、`hitLeft_eq_card_mul`、`minFac_mul_iff`、`cut_anti` 等 50 条 |
| `Scratch.farey_assemble`（76 行，exit=0） | `sift_cut3_of_uniform_budget`：`hP2 ⇒ 任务结论` |
| `Scratch.farey_task`（81 行） | `HP2` 逐字定义 + `task_of_uniform_budget : HP2 ⇒ 冻结陈述` |
| `Scratch.buch_g2a/g2c/g2d` | `prod_two_eq`、指数夹逼、级比形式 |
| 仓内 `FareyCubeSqrtDensityRatio` | `tail n`、`log_tail_error`（常数 8）、`mertensSecond`（∃C）、`tail_limit → 4/9` |
| 仓内 `GoldbachMertensSource` | `prod_one_minus_div_prime_eq`（**精确恒等式**）、`E₂p.abs_le` |
| 仓内 `FareyInitialSieveLower` | `initial_sieve`（`U ≥ U₀` 已证）、`farey_window_lower`、`elementary/truncation/choices/box` |

## 5. 领队的自我更正记录（避免后人重犯）

见 `ARCHITECTURE.md` §7：我曾断言「上界方向无 parity 阻碍」「`∃N₀` 足够大即可」——**都错**。
另外单项主项漏了 `∏_{q≤z}(1−2/q)`。这些更正必须保留在文档里。
