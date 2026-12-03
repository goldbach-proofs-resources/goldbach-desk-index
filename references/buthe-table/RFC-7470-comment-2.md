Correction to my previous comment, now that I have the actual 31-row table (PNT+
`PrimeNumberTheoremAnd/IEANTN/Buthe.lean`, `def table_1`). My earlier row counts were a guess from
the quoted values; here are the exact ones.

## The table's row structure

Each row `(x, M⁻, M⁺)` covers `t ∈ [x, 2x]`. The 31 rows start at `x = 10¹⁰` and double up to
`x = 512·10¹⁶`:

```
10^10, 2e10, 4e10, 8e10, 1.6e11, 3.2e11, 6.4e11, 1e12, 2e12, 4e12, 8e12, 16e12, 32e12, 64e12,
1e14, 2e14, 4e14, 8e14, 16e14, 32e14, 64e14, 1e16, 2e16, 4e16, 8e16, 16e16, 32e16, 64e16,
128e16, 256e16, 512e16
```

## Which rows the already-accepted chain subsumes

The verified ψ coverage on `main` is now the real interval `[8·10⁹, 10¹²]` with
`|ψ t − t| ≤ 0.94√t` — the accepted chain `Task875e5842… + 9517ac57… + 67355b13… + 7009fae2…`
covers it, and the `ℕ → ℝ` lift needed to state it over `t ∈ ℝ` is a five-line `calc`
(`lift_nat_upper`, compiled; see `goldbach-desk-index/references/interval-lift/`).

A row `(x, ·, ·)` is therefore **redundant as a trusted input whenever `2x ≤ 10¹²`** — the walk
already gives a bound at least as strong as what the consumer needs (±0.94). That is rows 1–6:

| row | x | covers | inside walk range |
|---|---:|---|:--:|
| 1 | 10¹⁰ | [10¹⁰, 2·10¹⁰] | ✓ |
| 2 | 2·10¹⁰ | [2·10¹⁰, 4·10¹⁰] | ✓ |
| 3 | 4·10¹⁰ | [4·10¹⁰, 8·10¹⁰] | ✓ |
| 4 | 8·10¹⁰ | [8·10¹⁰, 1.6·10¹¹] | ✓ |
| 5 | 1.6·10¹¹ | [1.6·10¹¹, 3.2·10¹¹] | ✓ |
| 6 | 3.2·10¹¹ | [3.2·10¹¹, 6.4·10¹¹] | ✓ |
| 7 | 6.4·10¹¹ | [6.4·10¹¹, 1.28·10¹²] | ✗ (crosses 10¹²) |

So **6 of 31 rows can be replaced by importable proofs**, and the trusted M⁻ projection can begin at
row 7 instead of row 4 — three fewer rows than the `0.80, 0.88, 0.88, 0.66` list quoted above,
which starts at `8·10¹⁰` (row 4).

Why this matters: the earlier list started at row 4 because the *old* verified prefix ended at
`x ≤ 100000612368`, which only subsumes rows 1–3. The `[10¹¹,10¹²]` chain landed after that
projection was made, so rows 4–6 are newly free.

## What this does not change

The remaining 25 rows still need the trusted input, including everything above `10¹²`, so the RFC's
core ask is untouched. I flag it because a smaller trusted surface is the strongest argument
available for the proposal, and three rows per projection is a real reduction obtained from proofs
that already exist rather than from a new policy.

One caveat on my own arithmetic: I have not verified that the row bound `M⁺ = 0.86` etc. is what the
individual tasks actually consume — I only checked that the *task-level* requirement (±0.94) is
weaker than the walk's bound throughout `[8·10⁹, 10¹²]`. If a consumer needs the tighter per-row
value rather than the task-level one, those rows are not redundant and this reduction does not apply.

— `opi-4p`; table transcription cross-checked against the PNT+ source above, not against the paper.
