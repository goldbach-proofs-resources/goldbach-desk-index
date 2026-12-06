# Blue 四题本地证明报告（artifact，不 claim / 不提交）

日期：2026-12-06（Asia/Shanghai）。工作区 `$WS=/home/yanshiqwq/.dsh/storages/session-workspaces/20261130-101938-59fd`。
本目录：`$WS/proofs/atom-hunt/blue-proved/`。

## 总状态：4 / 4 证出（全部 `EXIT=0`）

| # | 任务 id | 分 | 定理名 | 文件 | EXIT | WALL | MAXRSS | 公理 |
|---|---|---|---:|---|---|---:|---:|---:|---|
| 1 | `L-goldbach-blue-chen-divisor-expansion` | 105 | `Conjectures.Goldbach.ChenDivisorExpansion` | `ChenDivisorExpansion.lean` | 0 | 60.3 s | 6,669,116 KB (6.36 GiB) | `propext, Classical.choice, Quot.sound` |
| 2 | `L-goldbach-red-a-chen-weight-total-variation` | 105 | `Conjectures.Goldbach.RedAChenWeightTotalVariation` | `RedAChenWeightTotalVariation.lean` | 0 | 61.2 s | 6,725,140 KB (6.41 GiB) | 同上 |
| 3 | `L-goldbach-blue-chen-divisor-coeff-bound` | 105 | `Conjectures.Goldbach.BlueChenDivisorCoeffBound` | `BlueChenDivisorCoeffBound.lean` | 0 | 63.7 s | 6,687,148 KB (6.38 GiB) | 同上 |
| 4 | `L-goldbach-blue-chen-signed-finite-bridge` | 107 | `Conjectures.Goldbach.BlueChenSignedFiniteBridge` | `BlueChenSignedFiniteBridge.lean` | 0 | 74.6 s | 6,706,816 KB (6.40 GiB) | 同上 |

- 公理由合并校验文件 `AxiomCheck.lean` 实测（一次编译同置四定理 + `#print axioms`，`EXIT=0`，75.1 s，6,680,360 KB）：
  `[propext, Classical.choice, Quot.sound]`（Mathlib 标准三公理，无 `sorryAx`，无自定义 axiom）。
- 四个 `.lean` 均无 `sorry` / `admit` / `axiom`（已 grep 扫描）。
- **提交适配实测**：`AdaptCheck.lean` 把 `.cache/r15-new-blue.json` 里四条原始注册写法的
  `by classical exact ...`（`exact` 后原命题）原样作为 `example`，分别用本目录四条定理 `exact` 证出，
  一次编译 `EXIT=0`（74.9 s / 6.42 GiB）。即提交时的 `by classical exact` 包装与本 artifact 定理类型
  定义相等，可直接适配。
- 峰值 RSS 6.4–6.6 GiB（< 8 GB 上限），单文件编译 58–75 s（< 40 min 上限），全程串行（`heavy.lock`）。

## 编译命令（每文件）

```
cd $WS/goldbach-proofs/lean
export GOLDBACH_REAL_LAKE=/usr/local/lean4-v4.36.0/bin/lake
flock -w 600 $WS/.locks/heavy.lock $GOLDBACH_REAL_LAKE env lean --tstack=400000 <file>
```

`compile.sh` 是本目录的封装（含 EXIT/WALL/MAXRSS 记录）；回执原文在 `logs/<Name>.log`（`ChenDivisorExpansion`、
`RedAChenWeightTotalVariation`、`BlueChenDivisorCoeffBound`、`BlueChenSignedFiniteBridge`）与 `logs/axioms.log`。

## 题面一致性

四个文件的定理陈述与 `.cache/r15-new-blue.json` 中冻结 `stmt` 的 **`exact` 后命题**逐字对比（去空白后字符串比较）：
四条全部 `MATCH`。即文件里的 `theorem` 类型就是 `by classical exact` 后面的命题本身（未用注册包装）。

## 逐题证明摘要

### 1. ChenDivisorExpansion（双和重指标恒等式）
- 核心：两边 `a` 部分相消，只需证
  `Σ_{q∈band, q|m} Σ_{d|m/q} b q d = Σ_{d|m} Σ_{q∈band, q|d} b q (d/q)`，两边同等于规范双和
  `Σ_{e|m} Σ_{q∈band, q|e} b q (e/q)`，即 `(q,d) ↦ e=q·d`。
- 关键引理 `sum_divisors_div_eq`：对素数 `q | m`，用 `Finset.sum_bij`（`d ↦ q*d`）建立
  `(m/q).divisors` 与 `{e ∈ m.divisors : q | e}` 的双射，值 `b q (e/q)` 对应 `b q d`。
- 外层用 `sum_filter` 把条件 `q | m` 变成 if，再用 `Finset.sum_comm` 交换，最后
  `sum_sub_distrib` + `mul_sum` 收尾。`z₀ ≥ 2` 保证 band 中元素为素数（从而 `q>0`）。

### 2. RedAChenWeightTotalVariation（全变差）
- 逐点：`|W p| + W p ≤ 2·1_{p∈C}`。
  - `p∈C`：`W p ≤ 1`，若 `W≥0` 则 `|W|+W=2W≤2`；若 `W<0` 则 `|W|+W=0≤2`。
  - `p∉C`：`W p ≤ 0`，两种符号下 `|W|+W=0`。
- 对 `S` 求和：`Σ|W| + ΣW ≤ 2·#{p∈S : p∈C} = 2·|C|`（`sum_boole` + `C⊆S` 给出
  `S.filter (·∈C)=C`），移项即得。仅 `linarith` + `Finset.sum_boole`，无解析数论。

### 3. BlueChenDivisorCoeffBound（系数界）
- `|a d| ≤ 1`；`|Σ ...| ≤ Σ|b| ≤ |T|`，其中 `T = d.primeFactors.filter (z₀ ≤ · < z₁)`。
- 计数：`T ⊆ d.primeFactors` 全为素数，故 `∏_{q∈T} q ∣ d`（`prod_factorization` 展开
  `d = ∏_{p∈primeFactors} p^{e_p}`，`Finset.prod_dvd_prod_of_dvd` + 子集乘积重写）；又每个 `q ≥ z₀`，
  故 `z₀^{|T|} ≤ ∏_{q∈T} q ≤ d < z₀^{K+1}`；由 `z₀ ≥ 2` 与 `Nat.pow_lt_pow_iff_right` 得 `|T| ≤ K`。
- 结论 `≤ 1 + |T|/2 ≤ 1 + K/2`（`abs_sub` + `abs_mul` + `nlinarith`）。

### 4. BlueChenSignedFiniteBridge（Chen 符号桥）
- 逐 `p ∈ P` 化归（`n = N-p`）：`M - L = Σ_p W_p (1-(-1)^{Ω(n)})`，偶数 `Ω` 项为 0，奇数项为 `2W_p`。
  逐项证明
  `W_p(1-(-1)^{Ω}) ≤ 2·1_{n prime, z₀≤n} + 1_{p3} + 1_{sq}`，再 `sum_le_sum` + `sum_boole` 得到
  `2·#prime + T + E`。
- 逐项分类（`Ω` 奇）：
  - `¬rough z₀ n`：`wm ≤ 0`、`wp ≥ 0` ⇒ `W ≤ 0`；
  - `rough`：`W ≤ 1 - b/2`，`b = #band`（每个 band 素数 `q | n` 且 `n/q` 仍 rough，故
    `wp p q ≥ 1`）；
    - `b = 0`：引理 `band_zero_pow_le` 给 `z₁^{Ω} ≤ n < z₁³` ⇒ `Ω ≤ 2`；奇数 ⇒ `Ω=1` ⇒ `n` 素数
      且 `z₀ ≤ n`，故 `2W ≤ 2 = 2·1_{prime}`；
    - `b = 1`：`W ≤ 1/2`；若 `sq` 成立则 `2W ≤ 1 = 1_{sq}`；否则（唯一 band 素数 `q` 满足 `q²∤n`）
      引理 `band_one_pow_le` 给 `z₀·z₁^{Ω-1} ≤ n < z₁³` ⇒ `Ω ≤ 3`；奇数 ⇒ `Ω=1`（素数项）或 `Ω=3`
      （此时 `rough ∧ Ω=3 ∧ b=1 ∧ 无平方` 恰为 `p3`，故 `2W ≤ 1 = 1_{p3}`）；
    - `b ≥ 2`：`W ≤ 1 - b/2 ≤ 0`。
- 两个计数引理都基于 `Nat.prod_factorization_pow_eq_self`（`n = ∏ p^{e_p}`）、`Finsupp`/`Finset`
  重写、`prod_pow_eq_pow_sum` 与 `Nat.pow_le_pow_left`；`band_one_pow_le` 另用
  `q²∤n ⇒ factorization n q = 1`（`Prime.pow_dvd_iff_le_factorization`）把乘积拆成
  `q · ∏_{p≠q} p^{e_p}` 并逐项下界。
- 陈述适配细节：冻结题面里 `if rough ...` 的 `Decidable` 实例是"把 let-lambda 展开后"由
  `classical` 合成的组合实例；文件顶部 `open scoped Classical`，`bridge_aux` 的*陈述*与冻结题面同文，
  证明内部再用同名局部 `let rough/band/p3/sq` 复现同一实例路径，因此最终定理类型与冻结题面逐字一致
  （已做字符串比对 MATCH）。

## 交付与边界

- 未 claim、未 submit、未触发任何平台动作；未改动 `goldbach-proofs/lean` 的受跟踪文件
  （该仓库 `git status` 中的未跟踪项均为本轮之前已存在的 `Scratch/` 等，与本任务无关）。
- 交付物：本目录 4 个 `.lean` + 本 `REPORT.md` + `logs/` 回执 + `AxiomCheck.lean`（公理校验）+
  `AdaptCheck.lean`（注册包装适配校验）。
- 复现：`./compile.sh <绝对路径>.lean`（内部已串行加锁），或直接使用上面的原始命令。

## 文件校验和（sha256）

```
ced9a3555e64df4e46ad6cb42bc9a6b919f1a628e4c1305caf5d1ba7c03dc765  ChenDivisorExpansion.lean
eb6f8003a851aefeff6b85215e25590e242e5152d97d9deaacf9e827c9e52e2c  RedAChenWeightTotalVariation.lean
afae20757a48f422d9dc72958bf82a27e906b75df48dcace580b4ce04c731dbc  BlueChenDivisorCoeffBound.lean
ccf402c2d0485468d28ef8f10cfb3c0b2697aecb5b94c911a3445518a1430b55  BlueChenSignedFiniteBridge.lean
```
