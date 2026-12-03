# FINAL INVENTORY — Farey / Buchstab 族线的最终资产集

> 2026-12-03T14:15Z。**只列本机实测 `exit=0` 的产物**；未编过的一律显式标注 `⚠️ 未编`。
> 所有数字都是本机 `wc -l` / `grep -c` / `stat -c%s` 实测，不是估算。
> 路径根：`WS/goldbach-proofs/lean/`（Lean 侧）、`WS/proofs/buchstab-infra/`（文档侧）。

## 0. 资产表（按角色排序）

| # | 文件（`Scratch/`） | 行数 | 声明数 | olean（字节） | `sorry` | 编译 | 角色 |
|---|---:|---:|---:|---:|---|---|
| 1 | `buchstab_infra.lean` | **577** | **50** | **957 528** | 0 | **exit=0**（12:59，1 m 04 s） | **核心基建**：Buchstab 分解（加法主形态）+ I-A 1 维化 + `z₀=1` 全套 |
| 2 | `farey_assemble.lean` | **76** | **4** | **174 368** | 0 | **exit=0**（13:03，58 s） | 端到端装配：`initial_sieve` 给浅筛 ⇒ 通用 `z₀` 的 `hP2 ⇒ 任务结论` |
| 3 | `farey_task.lean` | **73** | **5** | **59 608** | 0 | **exit=0**（13:10，54 s） | **对桩层**：冻结任务陈述（`x1…x6` 逐字）⟸ `HP2` |
| 4 | `farey_u3.lean` | 47 | 5 | 54 352 | 0 | exit=0（12:15，56 s） | farey U=3 的早期归约：`任务 ⟸ CubeClaim`（被 #1–#3 取代） |
| 5 | `farey_u3_probe.lean` | 41 | 10 | 68 768 | 0 | exit=0（12:14，57 s） | 自包含探针：核验 `∏ … with …` 与 `{…｜…}.card` 两种逐字语法可解析 |
| 6 | `probe.lean` | 3 | 1 | 7 480 | 0 | exit=0（11:18） | 环境探针（`import Mathlib` 63 s 基线） |
| — | `buch_g1.lean` | 116 | 7 | 320 400 | 0 | exit=0（12:36） | （expert-buch）`mainTerm n √n/8 ≤ (1/18)·E n·mainTerm n (cut n 3)`、`E n → 1` |
| — | `buch_g2a.lean` | 108 | 8 | 286 848 | 0 | exit=0（12:44） | （expert-buch）`prod_two_eq`、指数夹逼 |
| — | `buch_g2c.lean` | 111 | 5 | 235 208 | 0 | exit=0（12:54） | （expert-buch）级比形式 |
| — | `p2_core.lean` | 309 | 12 | 370 272 | 0 | exit=0（13:17） | （expert-p2）逐层上界核心 |
| — | `buch_g2d.lean` | 157 | 5 | — | 0 | **⚠️ 未编（无 olean）** | （expert-buch）级比细化 |
| — | `buch_g2d2.lean` | 117 | 5 | — | 0 | **⚠️ 未编（无 olean）** | （expert-buch）级比细化 v2 |
| — | `buch_probe.lean` | 30 | 0 | — | 0 | **⚠️ 未编（无 olean）** | （expert-buch）探针 |

**我（expert-f2）交付的 `exit=0` 产物 = #1–#6；其中承担最终角色的是 #1/#2/#3。**

## 1. `import` 闭包（提交可行性）

| 文件 | `import` 集 |
|---|---|
| `buchstab_infra.lean` | `Mathlib`, `Conjectures.Goldbach.FareyInitialSieveLower` |
| `farey_assemble.lean` | 上 + `Scratch.buchstab_infra` |
| `farey_task.lean` | 上 + `Scratch.farey_assemble` |

**闭包 = 2 个仓内模块 + Mathlib**（`FareyInitialSieveLower` 在 verified-imports 白名单内、`import Mathlib` only）。
`Scratch.*` 三个模块的 olean 已复制到 `.lake/build/lib/lean/Scratch/`，`import Scratch.buchstab_infra` **实测可用**。

## 2. 模块级 API（可直接 `import` 引用）

### `Scratch.buchstab_infra`（`namespace FareyBrun`，50 条）

```lean
def hitExact (n p : ℕ) : ℕ    -- #{u ∈ window n : u ⊥ n ∧ minFac(u(n-u)) = p}
def hitLeft  (n p : ℕ) : ℕ    -- 同上，再限制 p ∣ u
def hitRight (n p : ℕ) : ℕ    -- 同上，再限制 p ∣ n-u

theorem sift_add_buchstab {n z z₀} (hn : 64 ≤ n) (h : z₀ ≤ z) :
    sift n z + ∑ p ∈ (good n z) \ (good n z₀), hitExact n p = sift n z₀     -- ★ 主形态（加法）
theorem sift_buchstab …                                                       -- 减法（由 omega 导出）
theorem sift_add_buchstab_one {n z} (hn : 64 ≤ n) (hz : 1 ≤ z) :
    sift n z + ∑ p ∈ good n z, hitExact n p = sift n 1                        -- z₀ = 1
theorem hitExact_eq_two_mul_left (hn : 64 ≤ n) (hp : p ∈ good n z) :
    hitExact n p = 2 * hitLeft n p                                            -- ★ 精确（非估计）
theorem minFac_mul_iff {n p v} (hp : p.Prime) (hpn : ¬ p ∣ n)
    (hne : (p*v)*(n-p*v) ≠ 1) :
    ((p*v)*(n-p*v)).minFac = p ↔ ∀ q, q.Prime → q < p → ¬ q ∣ v*(n-p*v)       -- ★ 2 维 → 1+1
theorem mem_hitLeft_mul_iff …                                                 -- iff 形式，条件全落在 v
theorem hitLeft_eq_card_mul (n p : ℕ) (hp0 : 0 < p) :
    hitLeft n p = ((range (2*n/3+1)).filter (fun v => p*v ∈ window n ∧
      (p*v).Coprime n ∧ ((p*v)*(n-p*v)).minFac = p)).card                    -- ★ u ↦ u/p 的 card_bij
theorem cut_anti …  /  theorem cut_4096_le_cut_3 …
theorem mainTerm_one (n) : mainTerm n 1 = scale n
theorem sift_one (hn : 64 ≤ n) : sift n 1 = (mask n).card
theorem P1_iff_coprime_count …
theorem sift_cut3_of_budget / sift_cut3_17_18 / sift_cut3_exists          -- cut n 4096 版
theorem sift_cut3_of_budget_one / sift_cut3_17_18_one / sift_cut3_exists_one -- z₀ = 1 版
```

### `Scratch.farey_assemble`（`namespace FareyAssemble`，4 条）

```lean
theorem one_le_cut_of_pos {n U} (hn : 1 ≤ n) (hU : 0 < U) : 1 ≤ FareyBrun.cut n U
theorem cut_le_cut_three {n U} (hn : 1 ≤ n) (hU : 3 ≤ U) : FareyBrun.cut n U ≤ FareyBrun.cut n 3
theorem sift_cut3_of_budget_gen {n z₀} (hn : 64 ≤ n) (hz₀ : 1 ≤ z₀) (hz₀z : z₀ ≤ cut n 3)
    (P1) (P2) : mainTerm n (cut n 3) - mainTerm n n.sqrt/8 ≤ ↑(sift n (cut n 3))
theorem sift_cut3_of_uniform_budget
    (hP2 : ∀ n, 64 ≤ n → ∀ z₀, 1 ≤ z₀ → z₀ ≤ cut n 3 → ⟨逐层预算⟩) :
    ∃ N₀, 64 ≤ N₀ ∧ ∀ n ≥ N₀, Even n → ⟨任务结论⟩                          -- ★ P1 免费
```

### `Scratch.farey_task`（`namespace FareyTask`，5 条）

```lean
theorem cut_three_eq (n) : FareyBrun.cut n 3 = ⌊(n:ℝ)^(1/3:ℝ)⌋₊
theorem mainTerm_bridge (n z) : ⟨桩 x3 逐字乘积形⟩ = FareyBrun.mainTerm n z
theorem sift_bridge (n z) : ⟨桩 x4 逐字 filter-card 形⟩ = FareyBrun.sift n z
def HP2 : Prop := ∀ n, 64 ≤ n → ∀ z₀, 1 ≤ z₀ → z₀ ≤ FareyBrun.cut n 3 →
    ((∑ p ∈ (good n (cut n 3)) \ (good n z₀), 2 * hitLeft n p : ℕ) : ℝ)
      ≤ mainTerm n z₀ - mainTerm n (cut n 3)                                -- ★ 唯一缺口
theorem task_of_uniform_budget (hP2 : HP2) : ⟨冻结任务陈述，x1…x6 逐字⟩      -- ★ 机检归约
```

## 3. 工程教训（本会话踩过的坑，按代价排序）

1. **`ring_nf` / `field_simp` 在含 `∑`/`abs` 的表达式上会指数级膨胀 whnf**，编译从 60 s 涨到 5–6 min 甚至超时。
   **本会话踩了三次**（expert-f2 一次、expert-buch 两次）。
   **对策**：先用 `Nat.cast_add`/`Nat.cast_mul` 之类**定向**改写成 ℝ 等式，再 `linarith`；**不要**对含大 `Finset.sum` 的式子用 `ring_nf`。
2. **`Nat` 截断减法陷阱**：从 `a = b - c`（Nat）**推不出** `c ≤ b`。`omega` 会给出反例 `c > b ∧ a = 0`。
   **对策**：把恒等式的**主形态写成加法**（`a + c = b`），减法形式从加法用 `omega` 导出；装配时用
   `rw [← Nat.cast_add, h]` 而不是 `Nat.cast_sub`（后者要 `c ≤ b`，正是拿不到的那个）。
3. **`simp` 的规范化是单向的**：当目标是 "显式形式 = 库 `def` 形式" 且两者 defeq 时，`simpa only [defs]` 会把
   两边都改写、**反而破坏 defeq**；而 `exact` 直接做 `isDefEq` 会成功。
   **对策**：能 `exact` 就别 `simpa`。实测 `x1…x6` 与 `FareyBrun.*` 连 `OfNat 3` vs `Nat.cast 3` 都是 defeq。
4. **"整段替换"会静默删除声明**：Lean 不会告诉你少了一个未被引用的定理（实测：删掉 3 条 I-A 定理后仍 `exit=0`）。
   **对策**：编译前跑声明清单 diff（`audit_decls.py --old … --new …`），任何删除逐条确认。
5. **`flock` 的选项必须写在锁文件之前**：`flock -w 7200 <lock> <cmd>`。BRIEF 里 `flock <lock> -w 3600 <cmd>`
   会报 `flock: 执行 -w 失败`。
6. **`/tmp` 每个 bash 调用是独立 tmpfs**（bwrap `--tmpfs /tmp`）⇒ 锁和临时文件都必须放工作区
   （`WS/.locks/heavy.lock`）；`nohup ... &` 也不跨调用存活（`--die-with-parent`）。
7. **内存仲裁**：`free` 读宿主 `/proc/meminfo` 但 PID namespace 隔离 ⇒ 看不到别人的 lean。
   本会话出现过 available 从 8.4 GB 掉到 738 MB 的瞬时低谷（并发编译）。**编译门槛 `available ≥ 5000 MB` + `pgrep -ax lean`/`lake` 双空 + 单一仲裁人**。

## 4. 冻结原因（三条独立量化路径，详见 `decisions/R2-farey.md`、`GATE.md`、`M2.md`、`PROJECT-2DBUCHSTAB.md`）

| # | 路径 | 量化 |
|---|---|---|
| 1 | **下界筛函数在 `s = 3` 处为空** | `s = log D/log z = 3`；κ=2 的 sifting limit `β₂ = 4.266450`（D–H 筛）/ `4.8339866`（β-sieve）⇒ `f₂(3) = 0`，与要求的 `17/18 = 0.9444` 差「整段区间」 |
| 2 | **`E₃` 抵消 ≡ 完整 Buchstab 递归** | 初等界 `\|E₃\| ≤ X·T(y,p)`，`T(y,p) ≍ log p` 对**一切** `y`（`T(p²,p)≈0.776log p`、`T(X,p)≈0.307log p`、`α→∞` 反升至 `1.083log p`）⇒ `\|E₃\|/M ≳ 0.547 log²p ≥ 1` |
| 3 | **逐层亏损积分超预算 6.4 倍** | 预算 `1.624%·M(z)`；基本引理级逐层亏损积分 `≈10.4%·M(z)`，与 `n` 无关 |

**真值不是 0**：`sift n (cut n 3)/mainTerm n (cut n 3) → 1.01624`（全窗口精确实测，`n` 到 `10^{10}`，余量 7.60%）。
⇒ 题面为真，卡的是**可证性**（parity/level barrier），不是陈述为假。

## 5. 已归约到的精确缺口

```lean
FareyTask.HP2  ⟺  「κ = 2、筛级 s = 3 的 Buchstab 求和上界」
              ⟺   Σ_{p ∈ (good n (cut n 3)) \ (good n z₀)} 2·hitLeft n p
                    ≤ mainTerm n z₀ − mainTerm n (cut n 3)
```
`task_of_uniform_budget : HP2 ⇒ ⟨冻结任务陈述⟩` 已 `exit=0` 机检。
**后人接手时：只需要证 `HP2`（= `σ₂(u)` 在 `u ∈ (2,4]` 的渐近，Ankeny–Onishi），把它喂给 `task_of_uniform_budget` 即可。**
