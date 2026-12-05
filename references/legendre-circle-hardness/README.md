# `L-legendre-circle-central-gain` is stronger than the parent (compiled hardness proof)

2026-12-05, read-only platform work (no claim, no submit, no repository changes).

The Legendre site's `blue-circle` task `circle-central-gain` (285 pts) asks for a signed central-arc
gain of at least `3n/2`. Using the freshly verified `Conjectures.Legendre.CirclePeripheralLoss`
(commit `04:16Z`, on main and in `verified-imports`), we compiled a 241-line theorem:

```
CentralGain (frozen statement, definitionally equal by Iff.rfl)
  + CirclePeripheralLoss
  ⇒ ∃ N, ∀ n ≥ N, ∃ p, p.Prime ∧ n² < p < (n+1)²
```

So **proving central-gain proves Legendre's conjecture for all large `n`** — it is not a lemma but a
strengthening of the endpoint. Claiming it would turn a 285-point task into "solve the parent".

## Where it stops, quantified

`central(n) = α·W_n + β·n` with `W_n = Σ_{n²<m≤n²+2n, m prime} log m`,
`α = 2Si(4π)/π = 0.94993934`, `β = 2−2α = 0.10012132` (matches exact values at n = 1000/3000/10000
to 0.05/0.14/0.48 %). The task `central ≥ 1.5n` is equivalent to

```
W_n ≥ 1.4736506016·n    (73.68 % of the PNT expectation 2n, for every large n)
```

The best unconditional short-interval result (Baker–Harman–Pintz 2001) covers windows of length
`x^0.525`; this window is `2n = 2x^0.5` at `x = n²`, shorter by `x^0.025`, and BHP gives existence
only, not 73.7 % of the mass. RH-conditional DGM gives `O(√x log x)` windows, again existence.

## Why the fresh peripheral-loss cannot be reversed

Peripheral loss is an **upper-bound** device: `−peripheral ≤ Σ w(m)·max(0, Gn(x_m) − 1_window)`, and
the right side is dominated by a Selberg **upper** sieve (`unit_interval_log_prime_bound ≤ 5n`,
`short_interval_log_prime_bound ≤ (4+ε)δn`). central-gain needs a **lower** bound on prime mass; the
parity problem of sieve theory blocks exactly that (the lower sieve function vanishes on primes).

The two RH-band tasks (285 each) are a different framework (signed zero sums); the verified
`RhZetaZeroSum` gives `‖Σ a(ρ)x^ρ‖ ≤ √x Σ‖a‖`, i.e. `O(log n)` here, while the tasks want
`≤ 1/2` and `≤ 1/4` — `~log n` times more phase cancellation, and the pair would give `2√x` windows
(stronger than DGM).

## Receipts

| file | EXIT | time | peak RSS |
|---|---|---|---|
| `CirclePeripheralLoss.lean` (3283 lines, independent rebuild) | 0 | 145 s | 6.98 GB |
| `CentralGainHardness.lean` | 0 | 44 s | 7.18 GB |
| `StatementMatch.lean` | 0 | 40 s | 7.24 GB |

Axioms: `[propext, Classical.choice, Quot.sound]`. See `REPORT.md` for the full analysis,
numerics and commands.

**Recommendation: do not claim `circle-central-gain`.**
