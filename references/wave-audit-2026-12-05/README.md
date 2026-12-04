# Independent audit of the AP/Mertens wave that closed on 2026-12-05

Between 02:28 and 05:30 UTC the desk removed 12 tasks from the open pool. Nine of them are cut tasks
in the AP/Mertens families; this note checks their **accepted sources** read-only from a separate
node (plus `fd554c12`, already audited in `../ap-certificate-audit/`).

Method: fetch `/goldbach/api/task?lemma=<id>` for the frozen statement, fetch the task file from
`main`, extract `theorem Conjectures.Cuts.Task<hash> : <type>`, compare **after whitespace
normalization**, and scan the source text for `sorry`, `axiom `, `native_decide`, `admit`, `unsafe`
and `Numerics`.

| task | bytes | lines | statement match | banned tokens | imports (short) |
|---|---:|---:|---|---:|---|
| `cut-0e967a3155da9256f344529e` | 19,035 | 424 | **yes** | 0 | `Task7e2611df…` |
| `cut-1c6ffb0b78114588719047b3` | 19,455 | 432 | **yes** | 0 | `Task7e2611df…`, `Task19b04fac…` |
| `cut-4e33773d67f6bcf436824860` | 1,400,795 | 27,106 | **yes** | 0 | `Main`, `GmUnsmoothPsiAp`, `FiniteFixedNonunitMangoldt`, `Task282492…` |
| `cut-580dd51523aef959cff5e8b9` | 1,284,449 | 21,904 | **yes** | 0 | `Main`, `Task282492…` |
| `cut-6692165cc8d1578a1f18fde8` | 19,065 | 424 | **yes** | 0 | `Task7e2611df…` |
| `cut-751981d20feb3ae25398cb5b` | 19,467 | 432 | **yes** | 0 | `Task7e2611df…`, `Task19b04fac…` |
| `cut-b9d2e78493adbb53a4b306f2` | — | — | **n/a** | — | file absent from `main`, API `proved=false` → withdrawn, not accepted |
| `cut-c604707a57db7f10932a41b7` | 19,438 | 432 | **yes** | 0 | `Task7e2611df…`, `Task19b04fac…` |
| `cut-e9a3a0bcb47900e0d0c65d8f` | 19,065 | 424 | **yes** | 0 | `Task7e2611df…` |
| `cut-eb40f0c1f4375adee70e78a6` | 19,456 | 433 | **yes** | 0 | `Task7e2611df…` |

**Result: 8 of 8 accepted cut tasks are statement-identical to their frozen text and carry no banned
token in the source.** The ninth (`b9d2e784`, 2,713 pts) was removed without being proved; it has no
file on `main` and the API reports `proved=false`.

## One thing worth flagging: two of them `import Main`

`cut-4e33773d` and `cut-580dd515` import `Main` directly — the `ResearchSupport/GRHSource` baseline
whose `riemannHypothesis` is a theorem of the repo. So those two accepted proofs are formally
relative to that baseline (policy-permitted; `Main`'s footprint is the standard three axioms).

**Correction (2026-12-05 06:05, refined 06:15):**

* `fd554c12` does not import `Main` directly, but its shared engine
  `Conjectures.Cuts.Taskdda15d2a3c0302f0daf61302` (704,859 B, 9,526 lines, 0 banned tokens) **does**
  `import Main`; the engine's proof is `ModFiveGridExactAssembly.dda15d2a_of_short
  ModFiveShortTerm.words …`.
* `Main` is the real thing, not an assumption: `lean/ResearchSupport/GRHSource/Main.lean` contains
  `theorem riemannHypothesis : RiemannHypothesis := New.zeta_zeros_on_line New.grh` (the proof is
  Levent Alpöge's, with Claude) plus the Dirichlet-L analogues. So importing it and applying
  `psi_sub_le_of_RH riemannHypothesis …` is a legitimate use of a proved theorem, not a hidden axiom.
* The engine's dependency `Taskc76ab08e…` contains lemmas that apply `riemannHypothesis` (lines
  9603/9630/9631: `zeroSumW_le_of_RH'`, `psi_sub_le_of_RH`, `sub_psi_le_of_RH`); those lemmas are
  in the mod-3 sections of that module.
* **Resolved (06:40): the mod-5 engine is GRH-conditional.** `ModFiveAnalyticTail.frozen_on_tail`
  (engine line 3041) is proved by a case split:
  * `n ≤ 10^12` → `route1plus_tail_five LFunction_ne_zero_of_half_lt_re …`, i.e. the **GRH theorem**
    `DirichletLNonvanishingRightOfHalf` from `GRHSource/Main.lean` (`:= New.grh`);
  * `n > 10^12` → `Conjectures.Cuts.Task0d2e6d8fd3e18d583d02444d …` — checked (statement matches,
    279 = 279 chars), and **its own proof is `Task0d2e6d8fAux.main_of_grh
    LFunction_ne_zero_of_half_lt_re`**, i.e. GRH again.

  So **both branches of `frozen_on_tail` use the GRH theorem**; the kernel-checked tiles
  (`by decide +kernel`) verify the grid/data, not the analytic input. The mod-5 path is therefore
  GRH-based over the whole range — the "zero-free-region certificate" is the data layer, and the
  analytic inequality comes from GRH.

  So below `10^12` the "certificate" rests on GRH; the kernel-checked tiles and the frozen tail
  cover the remaining range. Formally this is fine (GRH is a theorem in this repository), but the
  method is **not** an RH-free zero-free-region computation — it is a GRH-based proof with a
  computational tail.

Net: the AP certificates are RH-structured; in this repository RH is a theorem, so they are
formally unconditional — the distinction that matters is "uses RH" vs "does not", not "uses an
axiom".

## Caveats

* No local recompilation was performed (the desk accepted these files; rebuilding them here would
  cost 20–40 minutes each).
* The token scan is textual; it does not prove the absence of an axiom in a transitive import.
