# Erdős `-v2` counterexample audit (2026-12-05): closed negative

The `-v2` frozen formalizations were audited for the p640 failure mode (a frozen statement that does
not say what the original problem says, hence refutable). **No counterexample was found; the lottery
is closed.** Full log: `AUDIT-LOG.md` (204 lines, read-only; no claims, no repository changes).

## p501-v2 is not refutable — it is already proved externally
`L-erdos-p501-v2` is the Glazer comparator challenge (`elliotglazer/erdos501@218d1c1`), and that
repository's `Solution.lean` proves all its goals (independence of Erdős 501 from ZFC via Flypitch4,
and the NPS closed-set size-3 statement). So the task is a **port job**, not a counterexample job.

**It cannot be ported under the desk's single-file / import policy:**
* `Solution.lean` is 2.96 KB, but its import closure is **69 files / 2.06 MiB** (1.61 MiB with
  comments stripped) — barely under the 2 MiB single-file limit — plus a **2.15 MiB Flypitch4**
  dependency;
* `verified-imports` (6,701 modules) contains **no** `Erdos501` or `Flypitch` module, so the
  dependency cannot be imported;
* the external pin is Lean 4.34-rc1 / Mathlib `355bc1e` vs the desk's 4.36 / `fc4f59` — the audit
  hit a name clash (`ToMathlib` L485) and a projection error (`Closed` L389) on the port;
* the frozen statement's `Bool/Unit` language is not definitionally equal to the external `Func/Rel`
  one, so it would also need an `LEquiv` transport;
* the 69 modules are `private` and cannot simply be concatenated.

## p317 / p695 / p820 are genuine open problems
Their frozen statements are item-by-item equivalent to the original `formal-conjectures` modules; no
quantifier/constant/range substitution was found. The finite computations only give "no small
counterexample" (p317: no ±1 for 5 ≤ n ≤ 32, n=4 the exception; p820: 215 n ≤ 500 with H(n)=3), which
is not `¬` of the frozen statement. All four elaborate in Lean 4.36.

## Verdict
Close the `-v2` lottery. The only way to p501 would be a platform-side policy change (allow the
Flypitch/Erdos501 libraries or an external-lib port to 4.36), i.e. week-scale work outside a task.
