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

`cut-4e33773d` and `cut-580dd515` import `Main` — the `ResearchSupport/GRHSource` baseline whose
`riemannHypothesis` is a theorem of the repo. So those two accepted proofs are formally relative to
that baseline (policy-permitted; `Main`'s footprint is the standard three axioms). The odd-prime
certificate audited earlier (`fd554c12`) does **not** import `Main` — it is a self-contained
zero-free-region certificate. For anyone tracking "which accepted proofs sit on the RH baseline",
this is the split in this wave.

## Caveats

* No local recompilation was performed (the desk accepted these files; rebuilding them here would
  cost 20–40 minutes each).
* The token scan is textual; it does not prove the absence of an axiom in a transitive import.
