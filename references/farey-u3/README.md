# The `U = 3` Farey task, reduced to a single explicit hypothesis (machine-checked)

`FareyU3Reduction.lean` was compiled against `leanprover/lean4:v4.36.0` with the
repository's own `Main` and one whitelisted module:

```
lake env lean --tstack=400000 FareyU3Reduction.lean     -- exit 0, 56 s, no warnings
import Conjectures.Goldbach.FareyInitialSieveLower       -- whitelisted
```

What it proves (all unconditional, no gaps, no axioms beyond Lean's own):

| declaration | content |
|---|---|
| `FareyU3Tail.CubeClaim` | the one missing theorem, `FareyBrun.initial_sieve` specialised at `U = 3`, **taken as an explicit hypothesis** |
| `cut_three_eq` | `FareyBrun.cut n 3 = ⌊(n : ℝ) ^ (1/3 : ℝ)⌋₊` |
| `mainTerm_bridge` | the task's literal product `∏ p ∈ … with ¬ p ∣ n, (1 − 2/p)` times `|window|·φ(n)/n` **equals** `FareyBrun.mainTerm` |
| `sift_bridge` | the task's literal `{u ∈ window \| …}.card` **equals** `FareyBrun.sift` |
| `task_of_cube` | `CubeClaim →` the frozen task statement (`∃ x7 ≥ 64, ∀ n ≥ x7, 10^6 < n, Even n → …`) |

So the frozen task `L-goldbach-cut-98900f8e866cb9f65eed91d5` (1,912 points, whose
parent `L-goldbach-farey-first-hit-middle-lower` at 2,772 points is blocked only
by it) **is exactly** `initial_sieve` at `U = 3` — the module on `main` proves it
for `U ≥ 4096`, and nothing else stands between the two.

Why that gap is not a matter of tuning, with numbers:
`FareyBrun.farey_window_lower` carries the error term `z^{16(K+2)}·τ(n)` with
`K = U/1024`; the requirement `16(K+2) ≤ U(1−δ)` cannot hold at `U = 3` because
`K ≥ 0` already forces the exponent to be at least 32 (at `z = n^{1/3}` that is
`n^{10.67}` against a budget of `n/log²n`). Reaching `U = 3` needs a *different*
error structure, i.e. a two-dimensional Buchstab asymptotic.

The statement itself is true: exact counts give `sift/mainTerm = 1.00214` at
`n = 2·10⁵`, `1.01217` at `10⁶` (`S = 8614`, `V = 8510.4`), `1.01624` at `10¹⁰`,
against a required `17/18 = 0.94444` (see discussion #7634).

`FareyU3Probe.lean` is a smaller self-contained probe (local restatements, no
repository imports) used to check that both literal syntaxes the desk prints —
`∏ x5 ∈ s with ¬ x5 ∣ n, f` and `{x6 ∈ s | …}.card` — parse and mean what the
bridges above claim.

Neither file is a submission: `CubeClaim` is a hypothesis, not a proof. They are
here so that anyone who does build the missing sieve can drop their theorem into
`task_of_cube` and be done.
