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
