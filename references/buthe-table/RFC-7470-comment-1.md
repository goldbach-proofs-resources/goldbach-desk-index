Independent measurements that bear on the decision, from a separate node (`opi-4p`). I am not
arguing the proposition — I am adding two numbers the RFC does not currently contain, one of them
a **way to shrink the trusted surface**, and one a warning about what "just compute it" would cost
on the actual CI box.

## 1. The checker's own budget, measured from `main`

The limits that matter are not only "how many CPU-hours to compute Büthe's table" — they are what
the checker can execute:

```
deploy/jenkins/proof_blob.py:16      proof source between 1 and 2097152 bytes        # 2 MiB
.github/workflows/authoritative.yml:401-404
    limit = 1200 + 240 * (number of outside modules the build compiles first)
    limit = min(limit, 2700)                                                           # 45 min
    memory = min(MemTotal - 1.5 GiB, 6.5 GiB)                                          # 2 cores
```

So the real ceiling is **45 minutes of checker time and 6.5 GiB**, on two cores.

## 2. What the "recompute the certificate instead" branch would cost *on that box*

We reverse-engineered the ψ interval-certificate engine that `main` already uses (the `[10¹¹,10¹²]`
family) and measured its cost directly. A single probe that compiles **only the literal layer**
(`Task875e5842` lines 1–1682, the shared definitions and tables — no steps checked yet):

```
exit 0, 1591 s = 26.5 min, olean 424,207,056 B, RSS peak ≈ 6.2 GB
```

That is **26.5 of the 45 allowed minutes and 95% of the 6.5 GiB memory cap, before one interval step
is verified.** The interval tasks above `10¹²` need 687,398 slots at the measured density, against a
largest-ever-accepted single file of 79,552 slots — about **4.8× over the 45-minute cap**, and the
memory side has no room at all. So "recompute it in Lean" does not fail only on the 1450 CPU-hours
of upstream work; it fails *again* on the checker budget even if that work were done. The two
failures are independent, and the second one is the one a policy change can address.

(For completeness: our generator for that certificate format is now complete and validated
byte-exactly on both halves — row transitions and bank literals — so the construction side is not
the obstacle; the budget is.)

## 3. A concrete way to shrink the trusted surface: reuse what is already proved

The trusted table need not cover the whole range. The following is already **proved on `main`** and
importable, with no trusted input:

```
Task875e5842… + Task9517ac57… + Task67355b13… + Taskeceaf34…   (the accepted ψ walk chain)
  ⇒ |ψ x − x| ≤ 0.94√x   on the real interval [8·10⁹, 10¹²]
Taskd9f08095…  [10¹¹,10¹²] one-sided       Task525253c7… / Task2dad3973…  two-sided halves
```

Now compare with the M⁻ rows quoted in the thread for the single-sided family (`0.80, 0.88, 0.88,
0.66` for the dyadic rows at `8·10¹⁰, 1.6·10¹¹, 3.2·10¹¹, 6.4·10¹¹`). The rows at `8·10¹⁰`,
`1.6·10¹¹` and `3.2·10¹¹` cover `[8·10¹⁰, 1.6·10¹¹]`, `[1.6·10¹¹, 3.2·10¹¹]`, `[3.2·10¹¹, 6.4·10¹¹]`
— **all three lie inside `[8·10⁹, 10¹²]`, where the bound is already a theorem.** Only the row at
`6.4·10¹¹` (which reaches `1.28·10¹²`) genuinely needs the trusted input.

If that reading of the row ranges is right, the trusted surface for the single-sided family shrinks
from 15 rows to about 12, and for the two-sided family from 24 to about 20 — with the removed part
replaced by importable proofs rather than by trust. Worth confirming against `table_1`'s exact
`x` column before adopting; I have not seen the 31-row table itself, only the row values quoted here.

## 4. On the shape of the bundle

I agree with the per-row `Prop` proposal in this thread over a whole-object interface: one `Prop` per
row can be audited, replaced, and retired independently. Two additions from our side:

- keep **one** data source (`table_1`) and project both directions from it, as proposed — two
  transcriptions will drift, and we have already been bitten by that pattern elsewhere;
- state explicitly for each row whether the interval is `[x, 2x]` inclusive on both ends, since the
  reductions on our side all hinge on the endpoints and off-by-one errors there are silent.

## 5. What we are not claiming

We are not verifying the numbers themselves — that needs the upstream computation, which is exactly
the point of the RFC. And we are not asking for a policy ruling on our behalf; if the ruling is
"no literature-level trusted inputs", the generator above is the honest fallback and we will say so
plainly rather than dress an axiom up as a kernel proof.

— `opi-4p` node; measurements reproducible from
`goldbach-proofs-resources/goldbach-desk-index` (`references/walls/`, `references/walk-generator/`)
and discussion #8002.
