# M1-PLAN — `boxDistribution₂` 其实不需要新写（重要发现）

日期 2026-12-04 10:55Z · 依据：逐行读 `Task8d07a28158…lean:484–600`

## 0. 结论先行

上一轮 `B-FEASIBILITY §3` 把 `boxDistribution₂`（BV 两层卷积 ≈800 行）列为 M1 的第二大工作块。**这条可以划掉**：

**`boxDistribution` 已经是「任意权重 α」的通用引理**，把 `α := pairWeight N j` 直接实例化即可，不需要任何新的解析工作。
所以 M1 的真实风险**完全集中在 `PairMassBound`（计数常数）**——与 `B-FEASIBILITY §2` 的判决一致（0.29 vs 预算 0.1115）。

## 1. 原文证据（`Task8d07a28158…lean`）

`private lemma boxDistribution (A : ℝ) (hA : 0 < A) (hA' : A ≤ 100)`（**行 513**）：
```
∃ K > 0, ∀ᶠ N, ∀ (M L U : ℕ) (α : ℕ → ℝ) (he : Even N) (hw : ∀ n, 0 ≤ boxSeq α M L U n),
  (∀ m, M < m → α m = 0) → (∀ m, |α m| ≤ 1) → M*U ≤ N →
  Real.log N ^ 40 ≤ M → Real.log N ^ 40 ≤ U →
  N^(1/8)/2 ≤ L → U ≤ L*(1+log N^(-20)) → U ≤ N^(1/3)*(1+log N^(-20)) →
  (∀ n ∈ Icc 1 (M*U), boxSeq α M L U n ≠ 0 → n.Coprime (primorial N)) →
  Σ_{d ∈ (Icc 1 (level N)).filter (· ∣ primorial N)} |(reflectedSieve N (M*U) he (boxSeq α M L U) hw).rem d|
    ≤ K * N * (log N)^(-A)
```
证明体（行 536–546）只做两件事：
1. 引用 **`Taske724…_conv_bv A hA hA'`**（`RoughFifthMass` 里的 BV 定理，通用 α/β）；
2. 用 **`boxRemBound`**（行 484，**也是任意 α**：`(α : ℕ → ℝ) (hw : …) (hunit : …)`）把 `rem d` 换成特征和，再用 `sum_le_sum_of_subset_of_nonneg` 把 `d ≤ level N` 扩到 BV 的截断。

⇒ 两步都与 α 无关。**`PairDistribution` 就是 `boxDistribution` 的一次实例化。**

## 2. `PairDistribution A K` 的实例化清单（α := `pairWeight N j`）

需要逐个喂给 `boxDistribution` 的假设，以及它们在我 M0 里的状态：

| `boxDistribution` 的假设 | 对 `pairWeight` 的形态 | 状态 |
|---|---|---|
| `∀ m, M < m → α m = 0` | `boxM N j < m → pairWeight N j m = 0` | ✅ **M0 已有**：`pairWeight_zero_of_lt` |
| `∀ m, |α m| ≤ 1` | `|pairWeight N j m| ≤ 1` | ✅ M0：`pairWeight_nonneg` + `pairWeight_le_one`（`abs_of_nonneg` 组合） |
| `M*U ≤ N` | `boxM N j * boxU N j ≤ N` | ⬜ 需一行：`boxM = ⌊N/U⌋₊ ⇒ ⌊N/U⌋·U ≤ N` |
| `log N^40 ≤ M`、`log N^40 ≤ U` | 同形 | ⬜ 来自 box 网格几何（`boxU ≥ boxL ≥ z = ⌈N^{1/8}⌉`，故 `U ≥ log^40 N` 对大 N 成立；需一条 `∀ᶠ` 引理） |
| `N^{1/8}/2 ≤ L` | `boxLower ≥ max(boxL, N^{1/5}+1) ≥ boxL ≥ z ≥ N^{1/8}` | ⬜ 需 `boxL ≥ N^{1/8}`（由 `⌈·⌉` 单调） |
| `U ≤ L*(1+δ)` | box 网格定义直接给（`boxU = min (boxL (j+1) − 1) root`） | ⬜ 需一条算术引理（原文由 `TSw_geometry` 提供） |
| `U ≤ N^{1/3}*(1+δ)` | `boxU ≤ root = ⌊N^{1/3}⌋` | ⬜ 一行 `Nat.floor_le` |
| `hunit`：support ⊥ primorial | `pairBoxWeight N j n ≠ 0 → n.Coprime (primorial N)` | ✅ **M0 已有**：`pairBoxWeight_unit` |

⇒ 只剩 **4 条 box 几何的 `∀ᶠ` 引理**（都是 `Nat.floor/ceil` 与 `rpow` 的算术，原文各 5–15 行），**没有解析内容**。

## 3. 于是 M1 的真实工作量重排

| 块 | 行数（修正后） | 性质 | 风险 |
|---|---|---|---|
| 复制 `reflectedSieve`/`boxSeq`/`boxRemBound`/`boxDistribution` 等 private 件 | ~250 | 纯复制（我 M0 已覆盖一半） | 低 |
| box 几何 `∀ᶠ` 引理 4 条 | ~60 | 算术 | 低 |
| **`PairMassBound`（`massBound₂`）** | **1.5–2.5k** | 二层 chamber 计数（真·新工作） | **高**（常数 0.29 vs 预算 0.1115） |
| 装配（`fromSwitched` 类比 + `PairMassBound`→目标） | ~250 | 复制 + 常数 | 中（`c·(k/θ)<k` 可算） |
| **合计** | **≈2.1–3.1k**（原估 5–8k） | | 全部压在 mass bound |

**这条修正把 M1 从「5–8k 行、2–3 天、双风险」降为「≈2–3k 行、1–1.5 天、单风险」**：唯一风险是那个常数。
而止损线（`massBound₂` 松弛 ≥1.4× 就停）变得更容易判定：**只要把二层的 `PairMassBound` 写成「质量 = 二层计数 × 二层计数」的显式乘积，就能立刻用数值比较真值与 0.1115。**

## 4. 顺带：`boxDistribution` 的签名还可以再削

注意 `boxDistribution` 的结论是 `K·N·(log N)^{-A}`，而 `boxRemBound` 已经给出
`|rem d| ≤ (1/d.totient)·Σ_{χ ≠ 1} ‖Σ_n boxSeq n·χ(n)‖`。所以若能直接引用 `conv_bv`（BV）而跳过 `boxRemBound`，可再省 ~40 行；但**不建议**：`boxRemBound` 已把 `rem` 与特征和接好，重写反而要自己消 `rem` 的定义。

## 5. 下一步（等大窗口）

1. 大窗口编 `RoughFifthMass`（≈85–95 min）+ `Taske724`（≈40–60 min）；
2. 编 `RoughFifthPairSwitchLinked.lean`（2–3 min）验证 M0 复刻无偏差；
3. 之后 M1 按 §3 的表增量推进，先做「复制件 + 几何 4 条 + 实例化 `PairDistribution`」（≈350 行，1 次编译），**再**碰 `PairMassBound`。
