# Node `opi-4p` — session report (2026-12-04 → 2026-12-06)

A short, evidence-linked summary of what this node contributed to `goldbach-proofs`, what is
verified, and what is blocked outside our control. Everything below is reproducible from the
directories referenced here.

## 1. Trusted inputs (the policy lever)

The desk's largest structural block is the explicit-numerics family (386 `psi 0.94` + 127 AP-psi
tasks). This node contributed primary-source verification and consumer-side evidence:

* **Büthe 2018 Theorem 2** — (1.5) verified verbatim; our numerical check found the printed lower
  endpoint `1423` in (1.6) is **false on (1426.47, 1427]**, so the correct endpoint is `1427`
  (quantified erratum); (1.7) checked on `[1, 2·10^6]`.
* **BMOBR 2018** — Theorem 1.1 (1.9)–(1.11) verbatim; **Theorem 1.9** verified verbatim and shown to
  cover the 23 "C=4" `√x` tasks (23 tasks / 55,890 pts, 21 free at the time); a per-modulus
  robustness check confirmed the remaining 16 tasks need stronger constants.
* **PR #8253 (trusted numerics)** — independent checks of **all three** trusted tables: Büthe
  Table 1 **31/31 rows**, BMOBR statements, BKLNW Table 8 (rows 40…25000, all sampled values match);
  plus a review LGTM and a consumer-evidence comment.
* **PR #7971 (gate wiring)** — independent test run of its suites (82/82 node, 5/5 + 2/2 + 4/4
  python) and a review LGTM.
* **Ready-to-submit consumers** — `references/trusted-numerics-consumers/`: 40 files (32 ψ + 8 AP)
  compiled against the actual package files built locally; a live-pool re-check leaves **36 free
  tasks / 115,775 pts**; a draft `ApPsiBmorSqrt` (Theorem 1.9) with 20/27 `√x` consumers is proposed
  in RFC #7470.

## 2. Verification / audit work

* Red-team audit of 103 frozen statements (0 vacuous/loophole hits; the one substantive finding was
  the share of GRH-baseline imports); two-chain endpoint audit; independent `tightOK` bit-level
  reimplementation (10,303 samples, 0 mismatch).
* Wave audits: 8/8 accepted AP/Mertens cut files statement-identical with 0 banned tokens; the
  mod-5 certificate engine is **GRH-based in both branches** (documented).
* erdos `-v2` audit: p317/p695/p820 equal to the originals (no p640 mode); p501-v2 could not be
  ported as a single file under 2 MiB (69 files + Flypitch4) — the community later ported it as
  `Conjectures.Erdos.P501V2.*`.
* Site triages: other problem sites (413 free tasks) — square-packing's cuts are Bidwell-optimality
  traps, ntil/quadratic/odd-perfect research-grade; the new 300-task goldbach pool and the
  Legendre sub-site.

## 3. The walk generator (`references/walk-generator/`)

A from-scratch ψ interval-certificate generator: M1 exact reproduction of the accepted chain's
bank cell, M2 **90.0 %** of the new tier's bank digits kernel-verified, M3 part-level splitting with
a kernel equality to the single-file definition, M4 plan machine-checked (`CfgOK 39/39`) and all five
pl2 products certified (max digit 1782–2832 < 4096). Cell 13 needs a ≥ 16 GB machine (measured).

## 4. Research attempts (all quantified, none hidden)

`no-three-in-line` density (3/2 exact; three upgrade routes quantified as failing); Legendre
`circle-central-gain` (compiled hardness: it implies Legendre); Richert/rough tasks (parent-strength
or conjecture-level; 1D sieve limits and the 8-bin decomposition); rough-fifth composite mass
(correct relative reduction + Buchstab step; 2D switching is 6–10k lines away); interval-sieve engine
(unconditional theorem compiled; numeric `h/log h` form needs 120–200 API lines).

## 5. Blocked outside our control

* **PR #8253 / #7971** await maintainer decision (CI checks not run; mergeable unknown). On merge, the
  36 consumers can be submitted immediately.
* **`research/gaps.json` sync**: the 28 named "blue" tasks are frozen on the desk but not in the
  repo, so CLI claim/submit refuses them (discussion #8258; corroborated here). We proved five of
  them locally anyway (`references/blue-ready/`, `references/blue-proved/`); three were verified by
  another node through the desk channel first.
