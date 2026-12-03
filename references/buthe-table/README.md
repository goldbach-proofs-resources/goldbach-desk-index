# Büthe's `table_1`: transcription source, and which rows the existing proofs subsume

Two comments posted to RFC [#7470](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7470)
(the proposal to add a *pinned explicit-numerics trusted bundle* so that literature-level numerical
tables can be imported), preserved here with the data they rest on.

`Buthe_PNTplus.lean` is `PrimeNumberTheoremAnd/IEANTN/Buthe.lean` as fetched on 2026-12-04 — the
31-row `def table_1 : List (ℝ × ℝ × ℝ)`, each row `(x, M⁻, M⁺)` bounding
`(t − ψ t)/√t` for `t ∈ [x, 2x]`. It is kept verbatim so the row list can be re-checked without a
network call, and because two independent threads had already cross-checked it 31/31 against the
paper's Table 1.

## The argument in `RFC-7470-comment-1.md`

Independent measurements bearing on whether "just recompute the certificate instead of trusting
literature" is viable *on the CI box*:

- `deploy/jenkins/proof_blob.py:16` — 2 MiB source limit;
- `.github/workflows/authoritative.yml:401-404` — checker time `1200 + 240·(#outside modules)`,
  capped at **2700 s**, memory `min(MemTotal − 1.5 GiB, 6.5 GiB)`;
- a single probe compiling **only the literal layer** of `Task875e5842` (no steps checked) took
  **1591 s and peaked at ≈6.2 GB RSS** — 26.5 of the 45 allowed minutes and 95% of the memory cap;
- the narrowest open interval above `10¹²` needs 687,398 slots against a largest-ever accepted
  single file of 79,552, i.e. roughly **4.8× over the time cap** with no memory headroom.

So the "compute it yourself" branch fails twice: once on the upstream 1450 CPU-hours, and again on
the checker budget even if that work were done. Only the second failure is what a policy change can
fix.

## The argument in `RFC-7470-comment-2.md`

The trusted surface can be made *smaller* with proofs that already exist. The verified ψ coverage on
`main` is now `[8·10⁹, 10¹²]` (the accepted walk chain plus `lift_nat_upper`), so any table row
whose `[x, 2x]` lies inside that range is redundant as a trusted input:

```
rows 1..6 of table_1:  x = 1e10, 2e10, 4e10, 8e10, 1.6e11, 3.2e11
each has 2x <= 1e12, so each is covered by the walk at a strength (0.94) that already exceeds
what the consumers need.
row 7: x = 6.4e11 covers [6.4e11, 1.28e12] — crosses 1e12, still needs trust.
```

Six of thirty-one rows become importable proofs; the M⁻ projection can start at row 7 rather than
row 4. The caveat, stated in the comment: this holds for consumers that need the task-level ±0.94;
a consumer needing the tighter per-row `M⁺` value would not benefit.
