# WALK-FORENSICS — the ψ-interval certificate walk: can it be extended past `1e12`?

Author: agent `walk` (2026-12-04). Machine: `opi-4p` (11.9 GiB RAM + 16 GiB swap, Lean 4.36.0).
Every number below is marked **[measured]**, **[source]** (line reference), or **[derived]** (arithmetic
on measured/source data). Sources were fetched from
`https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/main/lean/Conjectures/Cuts/`
on 2026-12-04 04:30–04:37 and are stored in `src/` (md5 in §9).

---

## 0. Verdict (one paragraph)

**The walk cannot be extended by us past its current endpoint, and this is not a data-exhaustion
limit.** The data side (the bank / the three digit arrays) is *computable from the code* — the
`W11bPairs.sieve` is a wheel sieve built from the 49 prime patterns ≤ 562 (`base.lean:4403`, i.e.
`Task205278aa…lean`), so there is no external table that can "run out". The algorithmic side is also
generic: `A0`, `B`, `KS`, `NG`, the caps and the plans are per-file constants. **The real walls are,
in order: (1) every extension beyond `n = 1,000,002,830,605` needs a new `pCap4 = ⌊B/563⌋` and
therefore a freshly generated bank literal layer, and the generator is not in the repository
(`chain/gen/gen_final2.py`, referenced at `875e:743`); (2) producing one such bank literal layer is
already expensive: a single measurement of the *smallest* one (875e, `pCap4 = 532,864,747`) took
**1591 s = 26.5 min and ~6.2 GB RSS**; scaled to the cap needed for `3.16e12` (`pCap4 = 5.62e9`) that
is ≈ **279 min per attempt**; (3) the delivery budget is hard: `≤ 2 MiB` source
(`proof_blob.py:9`, `prepare_proof.py:141`), and for source-only submissions `60 min` compile +
`20 min` kernel replay (`verify_proof.py:25-26`), whereas the `[1e12, 3.16e12]` range needs
**687,370 slot checks = 8.64× the largest single file that was ever accepted (79,552)**.
The byte limit alone *can* be met (`make3` has no cap on `n`; n=1024 gives ≈1.83 MB), so bytes are
**not** the decisive wall. Two further source-level blockers exist for `B > 2^40`: `tight4`
(`875e:2398-2403`) is only proved for `n < 2^40` (`1.0995e12`) and `powTop_spec` (`875e:2205`) is
tied to it — `[1e12, 3.16e12]` has `B ≈ 2^41.5`, so even the copied proof text does not typecheck as-is.

---

## 1. What the walk actually is (inventory, with line numbers)

Five accepted modules form the `1e11 → 1e12` chain. All are one-file proofs; each imports the
previous one and proves a `Step`/`Holds`/`RangeBoth` statement over `ℕ` (the lift to `ℝ` is the
61-line `Taskd9f080958ad3af50edbe611e`).

| # | module | namespace | `A0` | `B` | rows | bytes | role |
|---|---|---|---:|---:|---:|---:|---|
| 1 | `Task875e5842896d193009aad8d8` | Psi12 | 100000612368 | 300002852880 | 994 (`r0`@16462 … `r993`) | 1,281,465 | full link (handle+rows) **[measured]** |
| 2 | `Task9517ac57ee2129528abaeb93` | Psi13 | 300002852880 | 500001947664 | ≈994 **[derived from width]** | 1,174,419 (first fetch; 2nd fetch truncated to 749,568 by proxy) | full link |
| 3 | `Task7009fae2c18e45438884b677` | Psi14 | 500001947664 | 1000002830352 | 249 (`r0`@16067) | 1,046,905 | full link (handle of the 5e11→1e12 tier) |
| 4 | `Task67355b135a5a1ae0ca134930` | Psi14 | 550132269072 | 775014072336 | 1117 (`r249`@14 … `r1365`) | 356,098 | rows only (imports #3) |
| 5 | `Taskeceaf3483a0ccb96f1573838` | Psi14 | 749848248336 | 1000002830352 | 1243 (`r1241`@14 … `r2483`) | 343,709 | rows only (imports #4) |

Structural identities used below (all **[source]**):

* geometry: one **slot** = `3145728 = 3·2^20` of `x`; one **record** `r` = 64 slots
  (`make3`'s `n = 64` in every row), i.e. `201,326,592` of `x`;
* `Holds a l h` = `base.lean:17908`; `Step` = `base.lean:17910`; `RangeBoth` = `Taska94…lean:8117`;
* the row builder: `make3` (`875e:3050`, `Psi14:3213`) with
  `hb : 0 < n ∧ A0 ≤ a ∧ a + 3145728*n ≤ B ∧ a % 6 = 0` — **no upper bound on n**; the proof
  obligation is `recordCheck3 … = true := by decide +kernel`;
* the engine functions: `slot`/`slots`/`recordCheck` (`875e:2357`/`2376`/`2385`), `cells`/`slotEnd` (`875e:2333`/`2353`), `addBounds`
  (`base.lean:18543`), `bits32` (`base.lean:18473`), `fastBits` (`base.lean:19249`),
  `W30Moment.mass` (`base.lean:19146`);
* the "literal layer": `natK`/`listK` (`875e:1004/1013`) is an elaboration trick — the source text
  contains only the *expression*, and the numeral is produced (and checked) by `by decide +kernel`
  at compile time. This is why a 1.3 MB source yields a 424 MB / 287 MB `.olean`
  (`Scratch/walk_probe_defs.olean` = 424,207,056 B **[measured]**; `Task205278aa….olean` = 286,672,072 B).

---

## 2. Forensics #1 — the data boundary: `secV2/secV3/secV4` and the maximum `x`

### 2.1 Where the tables are defined

`secV2`, `secV3`, `secV4` are per-link *section caches*; the real definition is `sec2/3/4`:

| item | 875e (Psi12) | 9517ac (Psi13) | 7009fae2 (Psi14) |
|---|---|---|---|
| `GK` (keys per group) | `519`: `261632` | same (imported) | same (imported) |
| `KS` (first lane key) | `748`: `424940720` | `835`: `443372444` | `835`: `451582883` |
| `NG` (page groups) | `750`: `71` | `837`: `33` | `837`: `46` |
| `WN := NG*GK+16` | `752`: `18575888` | `839`: `8633872` | `839`: `12035088` |
| `secOff s := 8*GK*s` | `831` | `918` | `918` |
| `secLen s` (cut at `WN`) | `832` | `919` | `919` |
| `sec2 s := secSum vals2 (secOff s) (secLen s)` | `834` | `921` | `921` |
| `sec3 s` (1× + 3× of two halves) | `835` | `922` | `922` |
| `sec4 s` | `837` | `924` | `924` |
| `secT2` (list literal) | `1350`: **9** entries | `1451`: **5** entries | `1546`: **6** entries |
| `secV2 s := lk1 secT2 s (sec2 s)` | `1360` | `1457` | `1553` |
| `secT3` / `secV3 s` | `1477` / `1487` | `1562` / `1568` | `1661` / `1668` |
| `secT4` / `secV4 s` | `1524` / `1534` | `1613` / `1619` | `1715` / `1722` |
| `digG sec g` (group digits) | `591` | `590` | `590` |
| `pageLitL g` | `1674` | `1721` | `1837` |

**[source + measured]** number of cached sections = `⌈NG/8⌉` exactly (9, 5, 6). I.e. the section
table is *sized to the link's own window* — it is a kernel-speed cache, not an external data supply.
Beyond the cache, `sec2 s` computes the section from `vals2` (the section sum of the product
windows), which is bounded only by `WN` and by the bank.

### 2.2 Coverage and the maximum supported `x`

`digG sec g = quickSlice (sec (g/8)) 16 (GK*(g%8)) (GK+16)` reads keys
`[KS + GK·g, KS + GK·g + GK + 16)`; section `s` covers 8 groups + 16 keys. The window is
`[KS, KS+WN-1]`; `k = ⌊2^24·ln x⌋` (`K0 = ⌊2^24 ln A0⌋-2`, `K1 = ⌊2^24 ln B⌋+2`, verified for all
three links **[derived]**).

| link | window `[KS, KS+WN-1]` | window `x_max = exp(end/2^24)` | link's own `B` |
|---|---|---|---:|
| Psi12 | `[424,940,720, 443,516,607]` | **3.025915799e11** | 300,002,852,880 |
| Psi13 | `[443,372,444, 452,006,315]` | **5.019045714e11** | 500,001,947,664 |
| Psi14 | `[451,582,883, 463,617,970]` | **1.002767119e12** | 1,000,002,830,352 |

**So the data of the last link supports `x` up to `1.002767e12`** — only `2.767e9` beyond `1e12`.
For the task range `[1e12,1e13]` one needs keys `⌊2^24 ln 1e13⌋ - ⌊2^24 ln 1e12⌋ = 38,630,968`
more keys, while the last window has only `46,311` spare keys. **Data coverage is short by 3.2× the
whole last window / by a factor 10 in `x`.**

### 2.3 The tighter, mathematical bound: the caps

The identity behind the walk is `finite_identity4` (`875e:1899`, valid for `n < 563^5 = 56,564,242,339,043`)
plus the three `trim_*` lemmas, each of which requires `n < (cap+1)·563^k` **[source]**. The file sets
`pCap4 = ⌊B/563⌋`, `tCap4 = ⌊B/563²⌋`, `qCap4 = ⌊B/563³⌋` (`875e:23-25`, `Psi14:22-24`). Hence the
*hard-wired* validity range is `n < (pCap4+1)·563`:

| link | `pCap4` | `(pCap4+1)·563 - 1` | `B` | room beyond `B` |
|---|---:|---:|---:|---:|
| Psi12 | 532,864,747 | 300,002,853,123 | 300,002,852,880 | 243 |
| Psi13 | 888,102,926 | 500,001,947,900 | 500,001,947,664 | 236 |
| Psi14 | 1,776,203,961 | 1,000,002,830,605 | 1,000,002,830,352 | **253** |

Moreover the exported theorem `scaled_psi4` is stated with the file's own constant
(`875e:2076`: `{n} (lo : A ≤ n) (hi : n ≤ B)`), so an importing file cannot use it beyond `B`.
**⇒ with the existing handle the maximal possible extension is 253 in `n` — i.e. nothing.**

---

## 3. Forensics #2 — the generator: is the walk reproducibly generatable?

### 3.1 Verdict: two halves, one reproducible, one not

The file splits into (a) the **literal layer** = the bank cells and the section cache, produced by
`natK`/`listK` calls whose *values* are only in the `.olean`; and (b) the **row literals** = the five
big integers `(a, l, h, u, v)` of each `make3` row.

**(a) The literal layer is generated by a tool that is not in the repository.**
`875e:743` says verbatim: *"Data of the instance (generated by chain/gen/gen_final2.py from the
grid file of chain/gen/grid2.py)"*. **[measured]** `grep -rn "chain/gen"` over the whole
`goldbach-proofs` tree returns nothing, and `find … -name "gen_final2.py"` finds nothing. The bank
declarations (`bp5_0 … bp15_37`, `pc5 … pc15`, `pck*/pcv*`) encode chunk boundaries `(a, n, cin, c, h)`
and the `dl/dh/ok` flags that make `bankPart` (`875e:679`) return the digits; they are validated at
compile time by `bankPart`'s own `Nat.beq` checks, but they must be computed from the actual histogram
of all `562`-rough integers `≤ pCap4` by tag. **An extension atom needs a new `pCap4 = ⌊B/563⌋`, hence
a new bank over a larger cap, hence this generator.**  UPDATE 2026-12-04: this layer has been
reverse-engineered and reproduced — `python3 gen.py bank` regenerates the ten source lines of
`Task875e` cell 5 byte-for-byte and decodes them to the true 21,247,036-digit histogram
(`WALK-GENERATOR-SPEC.md` §4.4). The *original* generator is still absent, but the encoding is no
longer a black box (remaining unknowns there are shape/kernel-speed only). Number of bank segments already grows with the
cap: `sumSeg segExpr t len 7 21` (`875e:401`) → `7 22` (`9517ac:400`) → `7 23` (`Psi14:400`), and the
`leafW` word cap grows `170` → `565` (`875e:380-381`, `Psi14:380-381`).

**(b) The row literals ARE reproducible from pure `Nat` arithmetic — and this has been DONE and
VALIDATED (see `WALK-GENERATOR-SPEC.md` §6 and `gen.py`): `python3 gen.py validate` reproduces the
`(u,v)` literals of `875e` r0/r1 and `Psi14` r0/r1 exactly (4 × 66-bit numbers, run 2026-12-04,
exit 0). The bank is not needed for them.** 
Each slot's state advance is exactly
(`base.lean:18543`) `addBounds a l h (t1,t2) = (l + 6·(t1·(4·baseL a) + t2·slopeL (a+3145728) 96)/F,
h + ceilQuot (6·(t1·(4·baseU a) + (t2+t1)·slopeU a 96)) F)` with
`(t1,t2) = (Σ_j bins(a,j), Σ_j j·bins(a,j))`, `bins(a,j) = #562-rough integers in (a+96j, a+96j+96]`
(`base.lean:18473`, `fastBits`, `W30Moment.mass`), `F = 2^24`. The pages/bank appear **only in the
`Bool` guards** of `slot` (`roomCheckUp`/`roomCheckLo` via `lo s k`/`up s k`) and in `RangeBoth`, not
in the `(u,v)` numbers. Consequently a Python generator of `(u,v)` only needs: the segmented 562-rough
sieve (`W11bPairs.sieve a`, `base.lean:4403` — 49 shifted memo patterns, all pure `Nat`), `bins`,
`baseL/baseU` (the 32×128-bit log tables `logLowTable/logHighTable` + `incLo2/incHi2`, see
`875e:2822-2866`), `slopeL/slopeU` (`base.lean:18157-18158`), `ceilQuot`. **All are pure integer
operations, no `Real`, no bank.** This is the reproducible part, and it is the part that defines a
`pCap4`-independent extension. (Not executed end-to-end here — no second compile was started; the
port target is 1:1 the functions cited.)

**The expensive, missing part remains the bank.** For `[1e12, 3.16e12]` the bank must cover
`pCap4 = ⌊3.1623e12/563⌋ = 5,616,834,209` (10.5× 875e's) and its tag range runs to
`⌊2^24 ln pCap4⌋ ≈ 3.96e8` digits.

### 3.2 Two source-level blockers above `2^40` (independent of the generator)

* `tight4` (`875e:2398`, `Psi14:2561`) proves `tightOK n` only for `n < 2^40`; its proof uses
  `have hcap' : n < 2^40 := lt_of_le_of_lt hcap (by decide : B < 2^40)` (`875e:2403`, `Psi14:2566`).
  `Psi14`'s own `B = 1,000,002,830,352` is already within 9% of `2^40`; `B = 3.16e12 ≈ 2^41.5` is
  outside. The comment at `875e:2394-2397` says the same proof was already widened once ("copy of
  T's proof with 40 and 34 in place of 37 and 31 … the range enters through `B < 2^40` only") and
  quotes the raw width budget `2.01e22` against the available `2.25e22` — i.e. it is **not** a
  verbatim-reusable proof text for `2^42`.
* `powTop`/`powTop_spec` (`875e:2201-2205`: `powTop = 38`, `powBits = 633`, `PAD = 11041811434`) are
  recomputed per link from `B` (Psi14: `powTop = 39`, `PAD = 13204820309`), so a new link needs new
  `powCand`/`powBits` values — computable, but part of the generator work.

---

## 4. Forensics #3 — kernel cost (measured) and slot accounting

### 4.1 Direct measurement of the literal layer

Experiment: `Scratch/walk_probe_defs.lean` = the first 1682 lines of `Task875e…lean`, i.e. exactly the
constants + engine definitions + **the whole literal layer** of Psi12 (`natK` bank parts, cells,
`secT2/T3/T4`), **without** the PART 0b/4 proofs and without the 994 rows. Compiled with

```
flock -w 7200 $WS/.locks/heavy.lock \
  $GOLDBACH_REAL_LAKE env lean --tstack=400000 \
    -o Scratch/walk_probe_defs.olean -i Scratch/walk_probe_defs.ilean \
    Scratch/walk_probe_defs.lean
```

Result **[measured, single run, not a benchmark]**:

| quantity | value |
|---|---|
| exit code | **0** |
| wall clock | **1591 s = 26.5 min** |
| produced `.olean` | **424,207,056 B** |
| peak RSS (sampled every 20 s) | **≈6.2 GB** (max sample 6,198,028 KiB) |
| system `available` at the low point | **≈948 MB** (from 8,034 MB before the run) |

Cost scales ~linearly with the cap (number of 562-rough integers scanned):

| cap needed for | `pCap4` | ratio to probe | projected local literal-layer time |
|---|---:|---:|---:|
| Psi12 (probe) | 532,864,747 | 1.00 | **26.5 min [measured]** |
| Psi14 (accepted 12-04) | 1,776,203,961 | 3.33 | ≈88 min [derived] |
| first link beyond `1e12` (`B=1.01e12`) | 1,793,960,923 | 3.37 | ≈89 min [derived] |
| `B = 3.1623e12` (task `59e1c58c…`) | 5,616,834,209 | 10.54 | **≈280 min [derived]** |

(The fact that Psi14 was accepted implies the platform's machine is at least ~1.5× faster than
`opi-4p`: 88 min local > the 60-min compile limit. At that speed the `3.1623e12` bank still needs
≈190 min → ≈3.2× over the compile budget; see §5.)

### 4.2 Slot accounting — the decisive per-file comparison

Kernel work is proportional to **slot checks**; grouping rows into larger `n` reduces only bytes, not
kernel work. `slots = width / 3145728`.

| file (accepted) | records | slots | bytes |
|---|---:|---:|---:|
| `Task875e…` (Psi12) | 994 | 63,616 | 1,281,465 |
| `Task9517ac…` (Psi13) | ≈994 | 63,616 | 1,174,419 |
| `Task7009fae2…` (Psi14 handle+rows) | 249 | 15,936 | 1,046,905 |
| `Task67355b…` (rows only) | 1,117 | 71,488 | 356,098 |
| **`Taskeceaf…` (rows only) — largest** | **1,243** | **79,552** | 343,709 |
| whole accepted chain `[1.000006e11, 1.0000028e12]` | 4,472 | 286,208 | — |

| open task | interval | width | slots needed | **× largest accepted file** |
|---|---|---:|---:|---:|
| `L-goldbach-cut-59e1c58c31d10c92ff839ba0` | `[1e12, 1e12√10]` | 2.162278e12 | **687,370** | **8.64×** |
| `L-goldbach-cut-cae381bd0714d9cb12994231` | `[1e12√10, 1e13]` | 6.837722e12 | 2,173,653 | 27.32× |
| `L-goldbach-cut-319c8c9ce11f69a667b147b6` (parent) | `[1e12, 1e13]` | 9.0e12 | 2,861,023 | 35.96× |

**[derived]** The `[1e12,3.16e12]` range is **2.16× the entire accepted `[1e11,1e12]` chain** and each
of the five accepted links was itself a separate file precisely because a single file must fit the
per-file budget. Grouping into `n = 512/1024/2048` does **not** reduce the 687,370 slot checks.

### 4.3 Bytes — compressible, therefore *not* the wall

Per-row text is `≈180 + n` bytes (measured per-record 236.2 / 237.6 / 246.3 / 247.0 B at n=64 on four
files; the `64`-hex argument `code` = 1 hex char per slot = 1 B/slot). The fixed "handle"
(constants + literal layer + PART 0b/4 proofs) measured **1,019,472** (875e) and **962,661** (Psi14)
*character* counts; the files are UTF-8 so true bytes are ≈2.4% larger ⇒ **≈1.04 MB / ≈0.99 MB**
(`notes/bytesplit.py` prints the split; row lines are ASCII so per-record numbers are exact). Projection for `[1e12, 3.1623e12]`:

| `n` per row | rows | per row | rows bytes | total with 1.02 MB handle | ratio to 2 MiB |
|---:|---:|---:|---:|---:|---:|
| 64 (current) | 10,740 | 244 B | 2.65 MB | **3.64 MB** | **1.74×** |
| 256 | 2,685 | 436 B | 1.17 MB | 2.19 MB | 1.04× |
| 512 | 1,343 | 692 B | 0.93 MB | 1.95 MB | 0.93× |
| 1024 | 671 | 1204 B | 0.81 MB | 1.83 MB | 0.87× |
| 2048 | 336 | 2228 B | 0.75 MB | 1.79 MB | 0.85× |

Required row density for 2 MiB: **≤0.498 MB/1e12**; current marginal row density **1.227 MB/1e12**
(needs 2.5× compression, achievable via larger `n` because `make3` has no `n` cap — `Psi14:3213-3214`).
**⇒ bytes are not the decisive blocker.**

---

## 5. Forensics #4 — the delivery budget (platform limits, with line references)

All in `goldbach-proofs/deploy/jenkins/` **[source]**:

| limit | value | file:line |
|---|---|---|
| proof source bytes | `2 * 1024 * 1024` = 2,097,152 | `proof_blob.py:9`; `prepare_proof.py:141`; `receive-webhook.py:29` |
| dependency compile | `30 * 60` s | `verify_proof.py:23` |
| submission (source) compile | `60 * 60` s | `verify_proof.py:25` |
| kernel verify | `20 * 60` s | `verify_proof.py:26` |
| kproof fast replay | `30` s | `verify_proof.py:27` |
| memory | `16g` | `verify_proof.py:68`, `:117` |
| `.kproof` uncompressed size | 512 MiB | `receive-webhook.py:30` |
| `.kproof` decoder caps | 200,000 constants / 50,000,000 exprs | `lean/CheckLemma.lean:381-382` |

* Source-only path: compile ≤60 min, kernel replay ≤20 min. `[1e12,3.16e12]` needs 8.64× the largest
  accepted per-file slot count ⇒ **over budget by ~8.6×** (independently: its bank needs ≈280 min
  local, ≈190 min at the platform speed implied by Psi14's acceptance ⇒ ≈3.2× over the 60-min compile
  limit).
* **Caveat / one untested avenue**: the client *by default* exports a `.kproof`
  (`tools/goldbach.py:501-566` `try_export_local_kproof` → `checklemma --export-kproof module`;
  `:1228-1242`), and the platform then takes `fast_track` and **skips** the source compile
  (`formal_proof.py:118-121`, `:144`, `:149`, `:155`; kproof replay is `verify_proof.py:682-761` with
  the 30 s limit). A `.kproof` is the module's kernel declarations as a flat pointer-free DAG
  (`CheckLemma.lean:368-374`), and the daemon reuses warm dependency bundles. Whether a 687k-slot
  leaf's kproof can fit 512 MiB and replay in 30 s is **not tested**; if it could, the 60/20-min
  limits would be bypassed, but the byte limit and the missing bank generator would remain. Suggested
  cheap test (not run here, to avoid another heavy process): export a kproof of the **already built**
  `Conjectures.Cuts.Task70efadc0fd4c627e103bd08e` (`.olean` = 289 MB on disk) with
  `lake env .lake/build/bin/checklemma --export-kproof …`, measure size and replay time.

---

## 6. Verdict, quantified

**Not extendable (within this environment / this delivery channel).** Ranked blockers:

1. **No generator for a new bank.** Any `B` beyond `1,000,002,830,605` needs a new
   `pCap4 = ⌊B/563⌋` and a regenerated literal layer; the generator named in the source
   (`875e:743`, `chain/gen/gen_final2.py`) is absent from the repository. The row `(u,v)`
   generator *is* reconstructible in pure Python (§3.1b); the bank chunking is the missing piece.
2. **Kernel/compile cost of the bank.** Even a first small step beyond `1e12` needs a bank of the
   Psi14 class (≈88 min local, accepted only because the platform is faster); `B = 3.16e12` needs
   ≈280 min locally. Each generator bug costs another full run. Probe measurement: **26.5 min /
   6.2 GB RSS for the smallest bank (875e)**.
3. **Per-file verification budget.** 687,370 slot checks for `[1e12,3.16e12]` = **8.64×** the largest
   accepted single file (79,552), against a 60-min compile / 20-min kernel replay budget (source-only
   path). The kproof fast path (30 s replay) is untested but *tighter*, not looser.
4. **No multi-task amortization.** The two premises of the parent task are terminal:
   `59e1c58c31d10c92ff839ba0` and `cae381bd0714d9cb12994231` both report
   `takes_cuts=false, cuts=[], cut_inputs=[]`; the parent `319c8c9c…` has
   `takes_cuts=false, cut_reason=cuts_closed`. And there is no *narrower* open ψ task inside
   `[1e12,3.162e12]` (all open ψ tasks with lower end ≥ `1e12` are wider: `[1e12,1e13]`,
   `[1e12,1e14]`, `[1e12,1e15]`, `[1e13,1e14]`, …) **[source: 738 cached task JSONs]**.
5. **Source-level range limits above `2^40`** (`tight4`: `B < 2^40`, `powTop_spec`) — even a
   hand-generated `B=3.16e12` proof would need this lemma re-proved, with the width budget at
   `875e:2394-2397` showing little room.
6. (Mathematical cap) `n < (pCap4+1)·563` binds at `B+253` — nothing to be gained from re-walking
   the same data.

**It is explicitly *not**: (a) data exhaustion — the sieve is computed from 49 small prime patterns
(`base.lean:4403`) and works for any range; (b) an algorithmic range limit — every constant
(`A0,B,KS,NG,pCap4,plans`) is a per-file parameter; (c) a `Real`/analytic obstruction — the walk's
`Step` is a pure `Nat` computation.

## 7. What would make `[1e12, 3.16e12]` (… `[1e12,1e13]`) feasible — concrete requirements

1. **Generator**: publish/reconstruct `chain/gen/gen_final2.py` (bank chunking + `NatK` literal layer +
   row states). Without it, no new link is writable at all.
2. **Budget**: either raise the per-file kernel budget from 20 min to ≥173 min (**8.64×**) — or allow
   ≥9 sequential files each ≤79,552 slots (needs 9 new sub-tasks for `[1e12,3.16e12]`; 36 for
   `[1e12,1e13]`) via re-enabled cut issuance; the two existing premises are terminal.
3. **Byte budget**: not binding if `n ≥ 512` rows are generated (1.95 MB total; 0.93× of 2 MiB).
   If `n` stays 64, need 1.74× more (3.64 MB) — impossible.
4. **Proof text**: widen `tight4`/`powTop_spec` from `B < 2^40` to `B < 2^43` (needed for `B=3.16e12`;
   `[1e12,1e13]` needs `2^44`).
5. **Compute**: one bank literal-layer build at `pCap4 = 5.62e9` ≈ 280 min wall + ≈8 GB RSS on this
   machine (extrapolated from 26.5 min at 5.33e8), plus the row generation/compile.

## 8. Reproduction steps (everything below was run)

1. Fetch sources (done into `src/`):
   `curl -sS https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/main/lean/Conjectures/Cuts/<Task>.lean`
   for the five modules in §1 (`md5sum` in §9).
2. Data-boundary numbers: `grep -n "def KS\|def NG\|def WN\|def secOff\|def secLen\|def sec2 \|def secT2\|def secV2\|def pageLitL" src/*.lean`; then
   `python3` arithmetic `floor(2^24*log(A0))-2`, `floor(2^24*log(B))+2`, `exp((KS+NG*261632+15)/2^24)`.
3. Row/slot accounting: `grep -c "make3 (prepC pageLitL)" src/*.lean` (rows) and
   `slots = (b-a)/3145728`; per-row bytes from byte totals split by line prefix (script in `notes/`).
4. Kernel-cost probe: `Scratch/walk_probe_defs.lean = head -1682 src/Task875e…lean`; build with the
   exact command in §4.1; log `proofs/atom-hunt/walk/logs/probe1.log` (`EXIT=0 ELAPSED=1591s`) and
   `logs/probe1.mem` (RSS samples); artefact `goldbach-proofs/lean/Scratch/walk_probe_defs.olean`
   (424,207,056 B).
5. Platform limits: `grep -n "MAX_PROOF_BYTES\|MAX_SOURCE_BYTES\|MAX_LEAN_BYTES\|SUBMISSION_COMPILE_SECONDS\|KERNEL_VERIFY_SECONDS\|KPROOF_CHECK_SECONDS" goldbach-proofs/deploy/jenkins/*.py`.
6. Task status/cut fields: `curl -sS "https://www.goldbach.tech/api/task?lemma=<id>"` for
   `319c8c9ce11f69a667b147b6`, `59e1c58c31d10c92ff839ba0`, `65043e34c83421b410c8ad60`,
   `cae381bd0714d9cb12994231`.

## 9. Evidence inventory (this directory)

| path | content |
|---|---|
| `WALK-FORENSICS.md` | this file |
| `PROBLEM.md` | the one-paragraph blocker for downstream handoff |
| `src/Task875e….lean` | md5 `c81edbc5ca555e8fd6832828d166ae1e` (1,281,465 B) |
| `src/Task7009fae2….lean` | md5 `2b3fe5284fa14b3ef6ae2b10f0800cca` (1,046,905 B) |
| `src/Task67355b….lean` | md5 `8e2e48291ff77d0e9cdf5b370a462029` (356,098 B) |
| `src/Taskeceaf….lean` | md5 `ea465f7361295db2b3f9e8d7dd0156ac` (343,709 B) |
| `src/Taskd9f080….lean` | md5 `060c1a0cb55c4439c2290f6721373ff4` (3,266 B) |
| `src/Task9517ac….lean` | md5 `94ada9d4ee04dba438a8f284986184e8` (**truncated fetch** 749,568 B; a first fetch returned 1,174,419 B / 16,388 lines; only range-derived numbers are used for this link) |
| `run_probe1.sh`, `logs/probe1.log`, `logs/probe1.mem` | the kernel-cost experiment (§4.1) |
| `goldbach-proofs/lean/Scratch/walk_probe_defs.lean/.olean` | probe source + 424 MB artefact |
| `WALK-GENERATOR-SPEC.md` | generator specification (state, data flow, emission, post-cut plan) |
| `gen.py` | **validated** row generator (PART A, `validate`) + **validated** bank literal layer (PART C, `bank`); emitter stub (PART B) |
| `notes_tables.txt` | the two 32×128-bit `logLowTable`/`logHighTable` hex literals, extracted from `Taska94:3658/:3660` |
