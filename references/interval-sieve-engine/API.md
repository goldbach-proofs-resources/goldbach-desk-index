# API — 区间 Selberg 上界筛（M1，R4 版）

## 0. 最终状态（2026-12-06 01:05）

| 文件 | 内容 | 编译 |
|---|---|---|
| `lean/IntervalSieve.lean`（94 行） | 区间筛 `intervalSieve` + 条件版 `interval_rough_bound` | EXIT=0 / 46 s / 7.03 GB / 公理 3 / 无 sorry |
| `lean/IntervalSieveUncond.lean`（~130 行） | **无条件**余项界 `interval_rem_le_one` + **无条件** `interval_rough_bound_uncond` | EXIT=0 / 49 s / 6.89 GB / 公理 3 / 无 sorry |
| 引擎 | `Conjectures.TwinPrimes.CofactorTwoLinearSieve`（verified 成员） | EXIT=0 / 92 s / 6.27 GB |

## 1. 核心定理（无条件）

```lean
namespace SievePortM1

def intervalSieve (A h : ℕ) (P : ℕ) (hP : Squarefree P) : BoundingSieve
--   support = (A, A+h]，weights = 1，totalMass = h
--   ν(d) = 1/d，筛素数 = P 的素因子

/-- 余项：`(A,A+h]` 内 d 的倍数个数与 h/d 相差 ≤ 1。-/
theorem interval_rem_le_one {A h P : ℕ} (hP : Squarefree P) {d : ℕ} (hd : 0 < d) :
    |(intervalSieve A h P hP).rem d| ≤ 1

/-- **无条件区间筛上界**。-/
theorem interval_rough_bound_uncond (A h : ℕ) (P : ℕ) (hP : Squarefree P)
    (z : ℕ) (hz : 1 ≤ z) :
    (intervalSieve A h P hP).siftedSum ≤
      h / normalizer (intervalSieve A h P hP) z + z^2 * (1 + Real.log z)^4
```

- `siftedSum` = `#{n ∈ (A, A+h] : Nat.Coprime n P}`（权 1）。
- `normalizer` = `Σ_{d ∣ P, d ≤ z} 1/φ(d)`（最优 Selberg 权下的主项分母）。
- 公理：三条标准（`propext, Classical.choice, Quot.sound`）；无 sorry。

## 2. 参数与常数

- 任意区间 `(A, A+h]`、任意平方自由 `P`、任意 `z ≥ 1`；无 `h` 下限。
- 取 `P = Nat.primorial Z`、`Z ≥ z`：`normalizer = Σ_{d≤z, squarefree} 1/φ(d)`。
  数值（`work/norm.cpp`）：z=10³→8.24，10⁴→10.54，10⁵→12.85，10⁶→15.15，
  与 `log z` 的比值 1.19 / 1.14 / 1.12 / 1.10（**→1**）。故 `normalizer ≈ log z`；
  标准 Mertens 型估计 `normalizer ≥ c log z`（锐版 c≈1，弱版 c≈0.35 可初等证明）即可得
  `siftedSum ≤ (2/c) h/log h + o(h)`（平衡 `z² log⁴z ≈ h/log z`）。
- **该 normalizer 下界是定理之外的标准输入**（本文件未证，见 §4）。

## 3. 素数转移（可直接组合）

`π((A,A+h]) ≤ siftedSum + Z`（`p > Z` 时 `p ∤ primorial Z`；`p ≤ Z` 至多 Z 个）。
与 §1 组合即得区间素数上界 `π((A,A+h]) ≤ h/normalizer + z²(1+log z)⁴ + Z`。

## 4. 能服务的后续任务

1. **短区间 roughness/素数上界**（quadratic-primes、erdos、Goldbach minor-arc 计数）：
   直接实例化 `intervalSieve` + `interval_rough_bound_uncond`，免去重复形式化 Selberg 最优权。
2. **任意 `BoundingSieve`**：引擎 `siftedSum_le_log_error` 已本地编译，可用于非区间支撑。
3. **反例警示**：R1/R2 已量化 1D 上界对 legendre 两 cap 不足（`C_large` 短商区间段发散）。

## 5. 缺口（差多少）

| 组件 | 状态 | 差多少 |
|---|---|---|
| 引擎 + 区间筛 + 余项界 | ✅ 无条件、已编译 | — |
| `normalizer ≥ c log z`（锐/弱） | ❌ 未证 | 250–400 行：`Σ_{d≤z}μ²(d)/φ(d) ≥ c log z`；路线：`μ²(d) ≥ 1−Σ_{p²|d}1` ⇒ 和 ≥ `H_z − Σ_p(1/p²)(1+log z) ≥ 0.35 log z − O(1)`（弱版 c≈0.35）。需要 `Σ_p1/p² ≤ 3/4`（telescoping）与 `H_z ≥ log z`（Mathlib 已有 `log_le_harmonic_floor`） |
