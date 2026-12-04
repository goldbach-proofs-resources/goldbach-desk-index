# Red-team audit: vacuity and statement-borrowing in the merged wave (2026-12-04)

Pure text audit (no compilation, no submissions) of the **85 tasks merged in the last two days** plus
the **18 free "one premise away" statements** from the triage table: 103 frozen statements in total.

| question | answer |
|---|---|
| how many frozen statements are vacuously true? | **0** |
| how many proofs borrow a stronger statement by `defeq`? | **0** |
| share of the wave's points that are vacuous | **0 / 85** |

The audit used three rules: R1 (an existential threshold combined with a threshold-independent upper
bound — the `Task2854c0f49` mechanism), R2 (numeric contradiction, `a ≤ x ∧ x ≤ b` with `b < a`),
R3 (empty interval or provably empty set, 66 interval checks plus manual reading). R1/R2 were
machine-checked over all 103 statements; R3 was manual.

**More useful than the zero result: the wave's real structure.** The 85 merges are not 51
independent results; they are the tails of **two task chains** — the explicit ψ/AP bound chain
(`ChebyshevRangeA94d.PsiVariantWalk.*`, ~50 small interval segments over `[8·10⁹, 10¹²]`) and a
Mertens/AP chain. 50 of the 85 statements are finite-interval (not asymptotic), and 23 files are
"thin wrappers" (<2500 B, 13 of them <1200 B, smallest 381 B) that import neighbouring `Task*`
segments and join them. Those wrappers are legitimate combinations of adjacent intervals, not a
stronger theorem applied by `defeq`.

**Where a single error could still collapse a chain**: the bottom walk modules (1–2 MB) that define
the interval partition. If one endpoint is wrong, ~50 downstream wrappers inherit it while each
wrapper is too small to show it. The next audit step is therefore to check, for two chains, that the
segment partition is seamless and non-overlapping and that the endpoint closures match the
statements. That audit is not part of this report.


## Second pass: the chain endpoints are type-guaranteed; the single point is one bit-level proof

`CHAIN-AUDIT.md` checks the two merged task chains end to end.

* **No gaps, no illegal overlaps.** `RangeBoth.comp` requires the intermediate endpoint to be the
  *same term* (the types must unify), so a hole or an overlapping join inside a chain cannot exist —
  Lean would reject the mismatched composition. Where a joint is covered twice, both segments are
  closed intervals, which is harmless for a `≤` bound.
* **Closure directions are consistent.** The one asymmetric statement (`0cef4a41`, lower side only)
  is not used as a two-sided bound downstream.
* **Coverage is complete.** The ψ chain `[8·10⁹, 10¹²]` is six segments; the AP chain over moduli
  `[3,105]` is nine segments (six of which cover the whole interval directly — redundancy, not a
  hole). All four concrete `RangeBoth A B` occurrences have `A < B`, so no vacuously-true segment.
* **The whole chain rests on one ∀-proposition.** The base module `Taska94d632…` (1.97 MB) proves
  `∀ x, 10⁸ ≤ x → x ≤ 10¹⁰ → |ψ x − x| ≤ 0.94√x ∧ 0 ≤ x` (line 9925). Both certificate families are
  proved, not assumed: `AllTags` is discharged by `PsiLogGrid.tightOK_all` (line 9927), and
  `tightOK_all (n) (2049 ≤ n) (n ≤ 10001334288) : tightOK n = true` (line 3808) is a mathematical
  proof over `n.log2`, `2^b`, `n % d` — not a `decide` and not `native_decide` (which is why it
  passes the token guard).
* **Blast radius.** If that bit-level argument is wrong, 7 direct downstream tasks and ~40 transitive
  ones inherit the error (`37c554ff` and `eceaf348` are each imported 14 times; the base itself 7).

So endpoint checking is finished — the type system already guarantees it. The only remaining
high-leverage audit is an **independent re-implementation of the `tightOK` integer arithmetic**
(`tightOK`, `rawBounds`, `absoluteTag`, around line 3747 of the same file) in Python, sampled over
10³–10⁴ tags. That is the next step and is not part of this report.
