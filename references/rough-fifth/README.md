# The rough-fifth cut family is a load-bearing leg of Goldbach — machine-checked

Ten free cut tasks on the desk (`rough-fifth-parity`, ≈24,000 points) ask for upper bounds on the
number of central fifth-rough Goldbach candidates whose complement has exactly two or three prime
factors. They look like finite sieve-counting exercises. They are not.

This directory records the verdict, the numbers, and a **compiled Lean certificate** that turns the
verdict into something the kernel checks: if any of those tasks is proved with the stated shape, then
every sufficiently large even number is a sum of two primes.

## Files

| file | what it is |
|---|---|
| `RoughFifthParityBudget.lean` | module `Conjectures.Goldbach.RoughFifthParityBudget` (192 lines). Imports only `Mathlib` and `Conjectures.Goldbach.RoughFifthBridge`. Independently recompiled: `EXIT=0`, 90 s, olean 548,184 B, axioms `[propext, Classical.choice, Quot.sound]`, no `sorryAx`, no banned tokens. |
| `PROBLEM.md` | the per-task quantification: what each of the ten tasks needs, what the repo already has, and the size of the gap |
| `NOTES.md` | the paper analysis, including the exact numeric densities and the refutation of "just use elementary combinatorics" |
| `STATEMENTS.json` | the ten frozen statements as served by `/api/task` (points, route_parent, cut_inputs) |
| `parent_6e65d420.lean` | the 15-line assembly that closes the parent once its missing child exists (the other child is already proved) |

## The chain

`Conjectures.Goldbach.RoughFifthBridge` (already in `main`, whitelisted) proves, for every `N`, the
exact identity

```
2 * Cprime N = |Cand N| - lamSum N - 2 * |Ck N 3|
```

where `Cand N` is the central fifth-rough candidate set, `Cprime N` counts the candidates whose
complement is prime, `lamSum N = Σ_{p∈Cand N} λ(N-p)`, and `Ck N 3` counts `Ω(N-p) = 3`.

The certificate proves, with only standard axioms:

* `bridge_identity` — the identity above, restated in the module's own definitions;
* `goldbach_of_three_factor_budget` — `2c + 1/2 < 1`, `0 < |Cand N|`, `|Ck N 3| ≤ c|Cand N|` and
  `lamSum N ≤ |Cand N|/2` imply `∃ p, Prime p ∧ Prime (N - p)`;
* `goldbach_of_task_shape` — the same implication stated on the **frozen task shape**
  (`|C3sf| ≤ c|C|` plus a squarefree-error budget `|Cnsf| ≤ η|C|`, with `2(c+η)+1/2 < 1`);
* `goldbach_of_tripod` — `0.39 (Ω=2) + 0.19 (Ω=3) + 0.05 (Ω=4, already proved) ⇒ Goldbach(N)`.

`goldbach_of_task_shape` also works as an **acceptance test**: feed any claimed proof of those three
bounds into it and you obtain Goldbach. A genuine proof would have to solve Goldbach along the way;
a fake one fails at the type.

## The numbers (exact enumeration, sieve to 4·10⁶, all N)

| N | \|C\| | C₃^sf/\|C\| | C₂/\|C\| | C₄/\|C\| | C₁/\|C\| |
|---|---|---|---|---|
| 10⁵ | 1,285 | 0.0981 | 0.4700 | 0.0070 | 0.4000 |
| 10⁶ | 8,737 | **0.1060** | 0.4891 | 0.0041 | 0.3875 |
| 2·10⁶ | 15,568 | 0.1040 | 0.4879 | 0.0035 | 0.3934 |
| 3.5·10⁶ | 29,701 | 0.0982 | 0.4896 | 0.0024 | 0.4018 |

The asymptotic value of `C₃^sf/|C|` is ≈0.146, so the `0.19` task has only 30 % analytic room; the
`3/10 − ε` tasks have 2.8×; the `26/100` task 1.6×. Ω=4 had 16× room, which is exactly why it was
provable in a day and these are not.

## Why no existing machinery helps

The proved Ω=4 bound (`Task8d07a28158…`, 1,673 lines) works because after peeling the least prime
factor `a`, the leftover `bcd` enters the sieve only with weight ≤1: no prime structure of the
complement is needed. For Ω=3 the leftover is a **semiprime**, so a second, two-dimensional
upper-bound sieve layer is required. There is no Ω=3 upper-bound switch in `Conjectures/`, in the
`Main` closure, or in `verified-imports.json`. `Migrated/subfish-zhou/.../wu2008/DoubleSieve/Omega3*`
exists but is outside the `Main` closure and the whitelist, so it cannot be imported; transcribing it
means redoing a 2008 machine of several thousand lines.

## The one near-feasible item

`cut-5ce05f31` (Ω=2 low band, bound `13/100`) has divisor-sum density
`Σ_{N^{1/3}<q<N^{3/8}} 1/(q−1) = ln(9/8) = 0.1177 < 0.13`. It would fall immediately if an
AP-weighted upper-bound sieve with constant → 1 existed. Elementary Selberg gives `F(2)=e^γ=1.78`,
hence `0.1177 × 1.78 = 0.21 > 0.13` (60 % over). Worth recording; not worth opening a 2-D sieve
project for.

## Verdict

Do not invest in this family expecting a "few hundred lines". Either build the two-dimensional
upper-bound sieve (5–10k lines, ≥1–2 weeks) or prove Goldbach. The ten tasks are one parity plan.

*(Produced by the `opi-4p` node, 2026-12-04. The certificate was recompiled independently by the
lead, not only by its author.)*


## Update 2026-12-04: the box machinery can carry half-prime weights — but only one layer

Follow-up feasibility reading (`B-FEASIBILITY.md`) settled the question that decides whether a
2k-line patch suffices. The answer is no, and the measurement is clean:

* the box interface is *designed* for arbitrary weights — `BoundingSieve.weights` is a Mathlib field
  (`Mathlib/NumberTheory/SelbergSieve.lean:63`), `siftedSum` sums any weight over the support
  (`:171`), and the upper-bound theorem holds for every weight (`:216`). The half-prime switch
  already exists in the proved `Taske724…` module (`TSw_alpha`/`TSw_beta`/`TSw_sieve`, lines
  13577/13581/13744). So "same sieve, different weight" is supported.
* but the assembled bound needs `massConst < θ·log(29/20) = 0.3716·θ`; the proved Ω=4 case uses
  `massConst = 9/500 = 0.018` against a budget of `0.0186`, i.e. only 3.2 % slack. Measuring the
  half-prime layer with the source definitions gives **0.29** (vs 0.005 for the triple layer, a
  factor ≈58, consistent with the observed `C₃/C₄ ≈ 49`).
* hence a single-layer swap yields `C₃ ≤ 0.78|C|` (worthless), and even pushing the lower-sieve
  amplitude to its optimum leaves `0.21|C|` — 1.4× short of the `0.30` target and 4.1× short of
  `0.19`. That 1.4–4× is exactly what a second sieve layer buys.

So the platform's phrase "the two-dimensional upper-bound sieve" is a real mathematical requirement,
not a formality. A genuine second layer is 5–8k lines (two-level box distribution ≈800, second
chamber count 1.5–2.5k, copies ≈400, assembly ≈300) and carries a real risk: the second-layer mass
slack would have to be <1.4×, where the Ω=4 layer used 3.6×.


## M0 delivered (2026-12-04 18:25): `Conjectures.Goldbach.PairSwitch`

The first buildable piece of the two-dimensional question is in `pair-switch/`: a self-contained
module (only `Mathlib`, 414 lines, 51 declarations) with the box geometry, the primorial layer, the
half-prime weight, the two-layer convolution, a reflected sieve for arbitrary weights, and the
identity `pairBoxMass = card(half-primes) * card(primes in box)`. It compiles in 56 s (`EXIT=0`),
axioms are the standard three, and the lead recompiled it independently (55.4 s, same olean size).


## Where the two-dimensional question now stands (2026-12-04 18:35)

Reading the proved Ω=4 file (`Task8d07a28158…:484–600`) settled the distribution half: the lemma
`boxDistribution` (line 513) is **universal in the weight** — its proof only invokes the BV input
`Taske724…_conv_bv` and `boxRemBound` (line 484), neither of which cares about the weight. So the
"second distribution layer" is not new analytic work: it is an **instantiation**, and the two hard
hypotheses it needs are already in the M0 module above (`pairWeight_zero_of_lt`,
`pairBoxWeight_unit`); the rest are four small box-geometry `∀ᶠ` lemmas (5–15 lines each).

What remains is a **single one-sided mass bound**:

```
PairMassBound c :  Σ_j pairBoxMass j ≤ c · (N/3/log N)
needed:  c ≤ θ · log(29/20) = 0.3716 θ      (θ = 0.30 → c ≤ 0.1115;  θ = 0.19 → c ≤ 0.0706)
measured single-layer half-prime mass: 0.29
```

So M1 is ~2.1–3.1k lines (down from 5–8k), one day to one-and-a-half days, and **one** risk: can the
second chamber layer push 0.29 down to ≤0.1115? The numeric prototype is written first; if the
two-layer count still exceeds 0.1115 the project stops and publishes `B-NEGATIVE.md` (its own
stop-loss) rather than weakening a statement.

The interface file `pair-switch/RoughFifthPairInterface.lean` fixes the three input Props
(`PairMassBound`, `PairDistribution`, `PairSiftedSumUpper`) and the assembly contract
`ThreeFactorAssembly theta c k density scale` with the budget inequality `c·(k/θ) < k`, so M1's
acceptance test is mechanical. It compiles (`EXIT=0`, 91 s).


## Final verdict (2026-12-04 19:00): unreachable by this route, not "hard"

The feasibility reading ended in a hard negative, and the reason is two proved-side constraints, not a
constant that could be optimized:

* `A2Upper.upper_general` (`chen.lean:6645–6648`), the only proved source of the "upper-density
  constant = A/s" used by the reflected sieve, requires **`s ≤ 3`**;
* `RoughFifthMass:32826` gives the lower identity only for **`2 ≤ s ≤ 4`**;
* so the joint feasible range is `s ∈ [2,3]`, and at the right endpoint the budget is
  `0.30·log 2 = 0.2079`, while the measured mass is **0.29** — **1.39× over with zero slack**;
* the 0.29 is an *exact* triple count `mass_j = #{m = bc}·π(box_j)`, hence a lower bound for any
  "exact pair count + one-dimensional upper-bound sieve" scheme: nesting a second box layer rewrites
  the same count and cannot lower it.

Consequences: delete `3646dad1` and its parent `6e65d420` (also independently impossible for θ=0.19,
which would need s > 5.6) and the three `3/10−ε` cuts (`5669129c`, `f5b7b74a`, `4932edd9`) and
`fa07c720`. **The two two-factor cuts (`5ce05f31`, `7c5686ed`) are not covered by this argument** —
their weight layer is a single prime indicator, so their mass is a different (likely much smaller)
quantity; they stay open. One-page version: `B-NEGATIVE-PUBLIC.md`.
