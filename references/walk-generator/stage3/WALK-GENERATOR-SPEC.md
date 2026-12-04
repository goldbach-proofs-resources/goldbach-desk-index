# WALK-GENERATOR-SPEC — how to generate a new ψ-interval walk atom

Hand-off spec for the `[1e12, 1e19]` family. Written 2026-12-04 by agent `walk`.
Companion files: `WALK-FORENSICS.md` (why the `[1e12,1e13]` tasks are not deliverable today),
`gen.py` (**executable**: the row engine of this spec is bit-exactly validated against two accepted
atoms; the emission half is a documented stub).

> **Status of this spec**
> * §2 (state/transition), §3 (data flow), §5 (file/row format), §8 (footguns), §9 (line numbers) are
>   read off the accepted sources, line by line.
> * §6 is *validated*: `python3 gen.py validate` reproduces the `(u,v)` literals of `875e` rows r0/r1
>   and `Psi14` rows r0/r1 exactly (see §6.3).
> * §4.4 (the bank literal layer) is **done and validated for a real cell**: `python3 gen.py bank`
>   reproduces Task875e cell 5 byte-for-byte and decodes it to the true 21,247,036-digit histogram
>   (remaining unknowns there affect only shape/kernel-speed, not values — see §4.4 item 8).

---

- **Toolchain pitfalls (this machine's Lean build):** `theorem` ignores section variables that do
  not occur in its type (use explicit binders); `lemma` is not a command; `import Scratch.x`
  resolves only under `.lake/build/lib/lean/` (symlink the olean there); the walk start must be
  `≡ 0 (mod 6)` (`875e:2324`) so `A0 = 1e12` is illegal.  See `stage3/RESULTS-m1.md`.

- **Tier constant chain (no free choices in this order):** `A0` = predecessor end state and
  `A0 % 6 = 0`; `B = A0 + k·3145728` **must lie on the slot grid** and be `>=` the tier end;
  `pCap4 = floor(B/563)` (the four-term identity is valid for `n < (pCap4+1)·563`); `pCap4`
  fixes the bank tag top `tg pCap4` and hence the number of bank cells (with `CW`); `CW` then
  fixes `TA = 4·CW` or `5·CW ≤ tg 563 − 1` and `KS = 17·CW` or `20·CW` near `K0`.  A non-aligned
  `B` (e.g. `1.01e12`) gives a wrong `pCap4`, a wrong bank layer and a walk whose slots do not
  start at the predecessor's end state.

- **Split modules must pass the *global* bank-last-cell index:** a generated module for a slice of
  the cells (e.g. cells 4..8 of 4..13) must still know that the real last cell is 13 — otherwise
  its last part is emitted with `ok = true` and the `p6f_hi` hypothesis (ok is
  `Nat.ble (succ b) (tg (succ hi))`) cannot unify; the failure surfaces as a bogus
  `maximum recursion depth has been reached`.  `emit_bank_module(..., last_bank_cell=13)`.

- **Compile memory is driven by the enumerated integer range, not by the literal volume:**
  `peak_GB ~= 5.5 + 2.4·(integers/1e9) + 3.5·(digits/1e9)` (measured: 1.5e6 ints -> 5.99 GB;
  5.33e8 -> 7.00 GB; 0.86e9 -> 7.56 GB).  On this 11.9 GiB box the ceiling is ~0.6-0.7e9
  integers per module; the small tier's cell 13 (0.93e9) needs ~7.8 GB and the complete
  layer (1.79e9) ~10-10.5 GB, i.e. a >= 16 GB machine.  Continuation recipe: `ROADMAP §2.4`.
- **Watchdog rule for big compiles on this box:** kill only if `available < 150 MB` **or**
  `swap used > 20000 MB` (22 GB swap; `available` 400-600 MB is normal paging and must NOT
  be a kill reason — a `<600 MB` rule killed a healthy compile at 417 MB).

- **Part-level splitting for big cells:** a cell can be emitted as a *chain* of modules
  (consecutive runs of parts; the first `cin` of a module is `partC` of the previous module's
  last part) plus an assembly module (`catP`/`foldLit`/`unfO`).  Every module of the chain
  must use its **own namespace** (`PsiB48`, `PsiB911`, `PsiB12`, ...): they all define
  `pCap4` and the engine, so two of them cannot be loaded into one file otherwise.
  `stage3/gensplit.py chain <cell> <maxd> <prefix> <ns> <outbase> <groups>` does this.

## 1. Two engines — do not mix them up

The brief for this task said "`St` / `blockStep`". That is the **older** engine (`Taska94…lean`,
used by `Task70efadc0…lean` up to `1e11`). The accepted `[1e11,1e12]` chain (and therefore any new
`1e12+` atom) uses the **W11b engine** (`Task205278aa…lean` + per-link atom files). Both are listed
because both appear in the import closure of the atoms.

| engine | where | state | transition | bound proved |
|---|---|---|---|---|
| PsiWalkFive/PsiLogGrid/PsiAffine (`blockStep`) | `Taska94…lean`:119 (`St`), :157 (`blockStep`), :1800 (`Step`), :8241-8251 (`roomCheckUp/Lo`, `baseL/baseU`) | `St := ⟨plo, phi, llo, lhi⟩` — bounds on the *scaled logarithm line* (`D = 10^30`, `D·log`, `gridScale = 2^20`, `fracScale = 2^24`) | `blockStep num den A h c ppLo ppHi s`: `llo' = llo + logIncLo A h`, `lhi' = lhi + logIncHi A h`, `plo' = plo + c·llo + ppLo`, `phi' = phi + c·lhi' + ppHi`; returns `none` unless `guardUp num den A phi'` and `guardLow num den (A+h) s.plo` | `BoundOn 47 50 a b` (a rational bound) |
| **W11b (`slot`/`cells`/`addBounds`)** | `Task205278aa…lean`:17908 (`Holds`), :17910 (`Step`), :18473 (`bits32`), :18543 (`addBounds`), :19249 (`fastBits`); atom files for `slot`/`cells` (`875e:2333-2385`, `Psi14:2496-2548`), `make3` (`875e:3050`, `Psi14:3213`) | `Holds a l h := (l:ℝ) ≤ accum a ∧ accum a ≤ h` — enclosure of the **ψ accumulator** (`accum n = 6·S·(ψ A + roughSum n) + correction A`, `base.lean`:17902-17908) | one **slot** of `3·2^20` integers advances `(l,h)` by the sieve counts and the integer log line; `cells` per cell of `3·2^w` integers, `slotEnd` = `addBounds` | `Step a l h b u v := Holds a l h → Holds b u v ∧ RangeBoth a b`, `RangeBoth` = `|ψ x − x| ≤ 0.94√x` on `[a,b]` (`Taska94:8117`) |

**The rest of this spec is about the W11b engine.**

---

## 2. State and transition (W11b)

### 2.1 Objects

```
Holds  a l h     : Prop   -- l ≤ accum a ≤ h        (base.lean:17908)
Step   a l h b u v : Prop -- Holds a l h → Holds b u v ∧ RangeBoth a b   (base.lean:17910)
Step.comp         : Step a l h b u v → Step b u v c y z → Step a l h c y z
make3             : (code n a l h u v : ℕ) → hb → recordCheck3 … = true → PLift (Step a l h (a+SP·n) u v)
```
`make3` (`Psi14:3213`, `875e:3050`) has **no upper bound on `n`** — the only geometric hypotheses are
`hb : 0 < n ∧ A0 ≤ a ∧ a + 3145728·n ≤ B ∧ a % 6 = 0`. Every accepted row uses `n = 64`, but
`n = 512 … 4096` is legal and is the main *byte* compression lever (§5.3). It does not reduce kernel
work.

### 2.2 Slot geometry

```
SP       = 3145728 = 3·2^20         -- width of one slot in x   (one sieve word)
slot a   = (a, a+SP]                -- integers scanned by one slot; requires a % 6 = 0
cells    = 2^(20-w) cells, each 3·2^w integers, 5 ≤ w ≤ 20; w = 5 + nibble_i of `code`
bin word = W11bMicro.fastBits a = 32768 fields of 32 bits;
           field j = #{n : a+96j < n ≤ a+96(j+1), n is 562-rough}        (base.lean:18473)
```
One slot: `x := 4·baseL a`, `y := 4·baseU a` (integer log bounds on the scale `2^46`),
`sl := slopeL (a+SP) (3·2^w)`, `su := slopeU a (3·2^w)`, `k1 := x >>> 22`,
`k2 := (y + 2^(20-w)·su) >>> 22` (the **key** = ⌊2^24·log x⌋ at the slot ends).

Per cell (`cells`, `875e:2333`; `Psi14:2496`):
```
b := a + sp;  x' := x + sl;  y' := y + su
m := 6·(bits &&& mask)                      -- mask = 2^(1<<<w) − 1: number of rough in this cell
l' := l + m·(x >>> 24)
h' := h + m·((y' >>> 24) + 1)
good := (y' ≤ x' + 4194304)
        ∧ roomCheckUp  a ((8·(h'+PAD) − lo s (x'>>>22) + 95)/96)
        ∧ roomCheckLo  b ((8·l − up s (y>>>22))/96)
```
and the *whole slot* additionally requires (`slot`, `875e:2357`, `Psi14:2520`)
```
K0 ≤ k1 ∧ k2 ≤ K1 ∧ k2 ≤ k1 + SPAN ∧ y ≤ x + 4194304
```
`lo s k` / `up s k` are the page-handle lane values (the counting data, §3.7).
`roomCheckUp a u` = `u ≤ 2·2^20·a ∨ ((u − 2·2^20·a)·50)^2 ≤ a·guardConstSq`
(`Taska94:8141`, `:8137`, `guardConstSq = (2·2^20·47)^2 = 9715284743028736`); `roomCheckLo` is the
mirror with `b`. The soundness lemma `roomCheckUp_sound` (`Taska94:8153`) is exactly
`u/(2·gridScale) − a ≤ 0.94√a`.

**Failure = `blockStep`/`slot` returns `none`.** For W11b the row check is
`recordCheck3 … = true`; it is `false` if any of: a slot guard fails, `slotEnd` disagrees with `(u,v)`,
or the `code`-derived `w` makes the cell geometry illegal. A failing row is a *certificate* failure —
the generator must repair the `w` of the offending slot (bigger `w` = fewer, wider cells; the accepted
files mostly use `w ∈ {16,17}`, sometimes 14/15, plus the more careful `PAD`/`enc` machinery).

### 2.3 The end state `(u,v)` of a record — the *bank-free* half

For `m = true` (`encD true` in every accepted row) `slot` returns
`slotEnd true a l h (t1,t2)` where `(t1,t2) = (Σ_j bins a j, Σ_j j·bins a j)` and

```
addBounds a l h (t1,t2) =
  ( l + 6·(t1·(4·baseL a)     + t2·slopeL (a+SP) 96) / F,
    h + ceilQuot (6·(t1·(4·baseU a) + (t2+t1)·slopeU a 96)) F )      -- F = 2^24
```
(`base.lean:18543`; `slopeL b span = (span<<46)/b`, `slopeU a span = ⌈(span<<46)/a⌉`,
`base.lean:18157-18158`; `baseL/baseU` from `rawBounds`, `Taska94:8241-8251`, §6.1.)

**This depends only on `a` and the 562-rough integers in `(a, a+SP]` — not on the bank.** That is why
the row end states are reproducible without Lean (`gen.py` PART A, validated in §6.3). The bank is
needed only for (i) the `w` choice (guards) and (ii) `RangeBoth` (the page totals feed `enc_math`).

---

## 3. Data flow: from prime patterns to one `r` record

```
                       (no external data anywhere: everything below is computed)
  primes ≤ 562 (49 of them, each with a small period pattern)
        │  W11bPairs.sieve a = mask XOR raw(a/6),   raw = 49 shifted memo patterns
        ▼                                            base.lean:4403 (sieve), :4455 (sieve_expr)
  W11bMicro.fastBits a : 32768 × 32-bit          base.lean:19249
        │  (bits32 a = the same via swarK;  base.lean:18473)
        ▼
  bins a j = #562-rough in (a+96j, a+96j+96]      ↔ atoms: roughRange 562 1 b   (base.lean:2823)
        │                                                      │
        │ (t1,t2) = (Σ bins, Σ j·bins)                         │ tag  tg n  (atom-file B.2, :246/:262)
        ▼                                                      ▼
  addBounds a l h (t1,t2)  ──► (l',h')        bank histogram H[t] = #atoms ≤ pCap4 with tag t
  (row end states u,v; §2.3)                     (bankSlice = sumSeg segExpr t len 7 m; :401)
                                                          │
                                          bank cells:  bp*/pc*/pck*/pcv*   (natK literals, L.2)
                                                          │  fold/unfold ovF/unfO/partO/partC (:657-700)
                                                          ▼
                                          bankV / bankT / slVV   (L.3-L.4, :1255-1300)
                                                          │
                                     pieceVal (pwin) = product windows with certificate
                                     (B.4, :469-515)      │
                       ┌──────────────────────────────────┼──────────────────────────────────┐
                       ▼                                  ▼                                  ▼
              vals2 = pl2·pieceVal                vals3a/b = plan·pieceVal              vals4 = pl4·pieceVal
                       │                                  │                                  │
                       ▼                                  ▼                                  ▼
              sec2 s = secSum vals2 (secOff s) (secLen s)   sec3 s (1×+3× of two halves)   sec4 s
                       └──────────────┬───────────────────┴──────────────────────────────────┘
                                      ▼
                 secT2/secT3/secT4  (list literals: the first ⌈NG/8⌉ sections)     secV2 = lk1 secT2 s (sec2 s)
                                      ▼
                      digG sec g = quickSlice (sec (g/8)) 16 (GK·(g%8)) (GK+16)     (:591)
                                      ▼
                      page literals: pageOfM / pageLitL  (8192 lanes × 96 bit; :1828/:1837)
                                      ▼
                      group states: gs0 … gsNG-1  = natK(groupStT (digG secV2 g) … )   (:1733-1779)
                                      ▼
                      slot handle: prepP/prepC → lanes loP/loD, upP/upD  (:980, :15778, :3114-3118)
                                      ▼
                      slot / cells / recordCheck3  (guards + end state)     (:2520-2548, :2496)
                                      ▼
                      make3 … (by decide +kernel)  = one `r` record        (:3213)
                                      ▼
                      wk0 … wkK  (Step.comp trees, 32 records each) → walk* → endState*/range*
                                      ▼
                      public theorem: ∀ n:ℕ, … |ψ n − n| ≤ 0.94√n  (then lifted to ℝ by the assembly file)
```

### 3.1 Constants and how they grow (read off the three links; all **[source]**)

| constant | meaning | rule | Psi12 | Psi13 | Psi14 |
|---|---|---|---|---|---|
| `A0` | walk start (= predecessor `B`) | chain | 100,000,612,368 | 300,002,852,880 | 500,001,947,664 |
| `B` | walk end | `A0 + 3145728·(Σ records)` | 300,002,852,880 | 500,001,947,664 | 1,000,002,830,352 |
| `pCap4` | atoms of the pair term | `⌊B/563⌋` | 532,864,747 | 888,102,926 | 1,776,203,961 |
| `tCap4` / `qCap4` | triples / quads | `⌊B/563²⌋` / `⌊B/563³⌋` | 946,473 / 1,681 | 1,577,447 / 2,801 | 3,154,891 / 5,603 |
| `K0`/`K1` | key range of the walk | `⌊2^24 ln A0⌋−2` / `⌊2^24 ln B⌋+2` | 424,940,742 / 443,372,459 | 443,372,455 / 451,942,596 | 451,942,592 / 463,571,659 |
| `K0` check | | `K0 = ⌊2^24 ln A0⌋ − 2` verified for all three links | | | |
| `CW` | bank cell width (digits) | chosen so the layout below holds | 21,247,036 | — | 26,563,699 |
| `TA` | first tag in the bank | `5·CW` (Psi12), `4·CW` (Psi13/14); `≈ tg 563 − 1` | 106,235,180 | — | 106,254,796 |
| `KS` | first lane key | `20·CW` (Psi12), `17·CW` (Psi13/14); `≈ ⌊2^24 ln A0⌋ − 24` | 424,940,720 | 443,372,444 | 451,582,883 |
| `NG` | page groups | `⌈(K1 − KS + margin)/GK⌉` | 71 | 33 | 46 |
| `GK` | keys per group | `32 · 8176 = 261632` (fixed) | 261632 | 261632 | 261632 |
| `WN` | window digits | `NG·GK + 16` | 18,575,888 | 8,633,872 | 12,035,088 |
| `TM/TP/HP1/HP2/HQ1/HQ2/UQ` | plan cut points | tag grid points (cell boundaries or `tg cap`) | B.7 | | `:847-860` |
| `EX/NM` | digit-exponent / mask digits | `EX=12`, `NM ≈ 1.22·WN` | 12 / 62,440,000 | | 12 / 65,170,000 |
| `PAD` | bound of the missed prime powers | `⌈6·S·powBits·ln2⌉` | 11,041,811,434 | 11,652,338,133 | 13,204,820,309 |
| `powTop` / `powBits` | prime-power exponent cap / bit sum | `B < 2^(powTop+1)`, `Σ (log2 p+1)` | 38 / 633 | 39 / 633 | 39 / 633 |

**Hard capability limits of the current template:** `tight4` (`875e:2398`, `Psi14:2561`) and
`powTop_spec` (`875e:2201-2205`) are only proved for **`B < 2^40`** (1,099,511,627,776; Psi14's B is
only 9% below it). Any `B > 2^40` (`3.16e12 ≈ 2^41.5`, `1e13 ≈ 2^43.2`) needs these two lemmas
re-proved for the wider range (the comment at `875e:2394-2397` records that the width budget is
`2.01e22` of the available `2.25e22`, i.e. the present proof text will not stretch by itself).

---

## 4. The generator: what it must produce, in which order

The template is an accepted atom (`Task7009fae2…lean` is the best base: it is the newest *handle*).
The generator has six blocks. §4.1-§4.3 and §4.5 are mechanical; §4.4 (bank) is the hard one.

### 4.1 Block 1: constants (`Psi14:14-36`, `:743-860`)
Emit `A0, B, pCap4, tCap4, qCap4, S'=2^24, K0, K1, SPAN, PAD, powTop, powBits, KS, NG, WN, CW, TA,
TM, TP, HP1, HP2, HQ1, HQ2, UQ, EX, NM, pl2, pl3a, pl3b, pl4, gridB, gridQ, gridQ2`, the
`TagBound`, `pairs4/triples4/quads4`, `hB`, `stAt`, `lowL/upL`, `GroupGood`, `Reads`, `PlanOK`,
`OnGrid`, `GridOK`, `CfgOK` structures. All by the rules in §3.1; the file then **checks** its own data
by `decide` (B.9 `CfgOK`, `SeedBounds`, plus `PlanOK`/`GridOK`/`OnGrid` in the proof block), so a wrong
constant fails the compile at a named lemma.

### 4.2 Block 2: the engine block (verbatim)
Copy `875e:121-980` / `Psi14:590-980` (sieve-adjacent engine, `bins/bits32`, `tg` and its page machinery,
`pwin/pfull/pieceVal`, `quickSlice`, `prepP/loP/upP`, `groupSt/seqSt`, `pageOut/pageOf`) and
`Psi14:2496-2548` + `:3114-3216` (`cells/cell3a/cell3b/slot/slots/recordCheck3/loD/upD`). These are
generic over the constants and must be copied byte-for-byte.

### 4.3 Block 3: the cumulative tables and the products (`Psi14:1255-1300`, `:1300-1540`)
`bankT`/`bankV`/`slVV`, `tb*`/`tbT`/`tbV`/`cumBK`, `v2_*`, `prA/prB/prC`, `secT2/3/4`,
`qAAx…qCCx`, `qk0..`, `slQT/slQV` etc. Each entry is `(startKey, len, literal)` or a
`pieceVal … bankV slVV KS WN (p1,p2,p3,p4)` expression; the cut points are the grid points of §4.1.
Again: emit the expression; the kernel computes the value (see §4.4 for the literal layer).

### 4.4 Block 4: the bank literal layer — **DONE for a real cell (validated)**

**Status: reverse-engineered and reproduced.** `python3 gen.py bank` regenerates the ten source
lines of `Task875e` **cell 5** (`bp5_0…bp5_4`, both comments, `pc5`, `pck5`, `pcv5`) **byte-for-byte
identically** to lines 1075-1084 of the accepted file, and decodes every part back to the **true bank
histogram** (21,247,036 digits, "ALL MATCH", exit 0; 2026-12-04).  The only input is the sieve
(562-rough integers), not any stored number.

What a cell is: `CW` 16-bit digits = the histogram of all 562-rough integers `≤ pCap4` by tag over
`[cellStart, cellStart+CW)`.  A cell is emitted as *parts* (`bankPart`), folded cell literal
(`foldLit`) and unfolder (`unfO`). The rules (all read off cells 5-15, verified on cell 5):

1. **The tag function** `tg` (`875e:207-262`) is `>>> 48` of a quadratic phase per tag *page*:
   `raw2` on the **sharper** 14-digit `lo2/hi2` + `tabLo2/tabHi2` (32×128-bit hex tables,
   `875e:232-233`), `base72 = 2^72·raw2.lo/D + 2^43`, `lin72 = 2^72/n`, `quad71 = ⌈2^71/n²⌉`,
   `pageLen(n) = 1 (n≤24576) | 24·2^⌊log2((n-1)/24576)⌋ (n≤69206016) | 98304`,
   `pageStart(n) = 1 + pageLen·⌊(n-1)/pageLen⌋`, `tg n = (base72 n0 + lin72 n0·u − quad71 n0·u²)>>48`
   with `n0 = pageStart n, u = n−n0`.  **[validated]** the cut tags below come out exactly.
2. **Parts = consecutive leaves, greedy by integer ratio.**  Leaf units are the bank tree's leaves
   (`rowLeaf rho` = integers `(192ρ, 192ρ+192]`, `leafS i q`, `blockL e j`, `leafW w` — geometry at
   `875e:346-381`).  A part is a maximal run of consecutive leaves with `hi/lo ≤ R`, where `lo` is the
   first integer of the run and `hi` the last integer of the candidate last leaf.  **R = 1.4995**
   (the interval consistent with cells 5 and 6 is `(1.4987, 1.4996)`).
3. **Tag boundaries of the parts:** `a₀ = cellStart` (a grid multiple of `CW`, *not* a tag of an
   integer); for `i ≥ 1`, `a_i = tg(first integer of part i) − 1`; the last part ends at
   `cellStart + CW`; its J is truncated to the leaves whose atoms have tag `< cellEnd` (the file
   asserts this by `Nat.ble (Nat.succ cellEnd) (tg (lastInteger+1))`).
4. **J expression** = right-nested `jn` of the leaf units, e.g.
   `jn (tree rowLeaf 0 6) (jn (tree rowLeaf 0 7) (tree rowLeaf 0 8))`.  For big parts the accepted
   files factor *several* leaves into one dyadic block (`tree rowLeaf 2 k` = 4 leaves,
   `tree (leafS i) 6 q` = 64 leafS-leaves); that factorization changes only the printed shape, not the
   decoded digits (the join is associative), and its exact rule is the one remaining unknown.
5. **Folding per part:** `c = 16`, `h = ⌈n/c⌉` for cells 5-12; from cell 13/14 on the files use
   `c = 8` / `c = 4`.  `c` only affects kernel speed (`unfO` has `log2(c)` stages), **not
   correctness** — any `c ∈ {2,4,8,16}` with `h = ⌈n/c⌉` yields a valid literal (the file's own
   `bankPart`/`foldLit` round-trip checks it).  Carries: `cin₀ = 0`,
   `cin_i = (partC bp{cell}_{i-1}.val h_{i-1})` (numeric value 0 in cell 5); `cy` = digit of J at
   `a+n−base`; the literal is `ovF (16/c) h (cutSeg J a n + cin) c + (65536+cy) << 16h`.
6. **Flags:** `dl = false` for part 0 else `true`; `dh = true` for all but the last part;
   `ok = true` except (a) part 0 when `firstInteger−1 ≥ 385`: `Nat.blt (succ (tg (firstInteger−1)))
   cellStart`; (b) the last part: `Nat.ble (succ cellEnd) (tg (lastInteger+1))`; the very last cell of
   the bank uses `ok = true`.
7. **Cell assembly:** `pc = catP` tree over `unfO c h (partO bp_i.val h)`, recursively split at
   `⌊k/2⌋`, each node's shift `= 16·(sum of the left subtree's n)`; `ch = ⌈CW/16⌉`
   (`pck = natK (foldLit 16 ch pc)`, `pcv = unfO 16 ch (partO pck.val ch)`).
8. **What is still unknown (and why it does not block correctness):** (i) the exact `R` inside the
   interval above; (ii) the dyadic factorization of J for big parts; (iii) the `c = 16→8→4` rule;
   (iv) the `CW`/grid choice (`TA = 4·CW` or `5·CW`, `KS = 17·CW` or `20·CW` — a layout choice of the
   generator).  None of them affects the *decoded value*; (i)+(ii) affect the partition of the cell
   (and `bankPart`'s self-check must pass for it) and (iii) affects kernel speed only.

**Generalizing to a new tier** — all of the above is parametric; only three inputs change:
`pCap4 = ⌊B/563⌋` (bank tag range becomes `[TA, tg pCap4]`, so more cells), the grid (`CW,TA,KS,NG,
WN` by the layout rules of §3.1), and the `lift`/`tight4` proof block (§3.2/§8.11).  The leaf units for
the bigger tiers already exist in the template (`leafS`, `blockL`, `leafW`; formulas `875e:346-381`),
and their atoms can be enumerated from the same sieve.  The one-off cost is the kernel time to evaluate
the literals (§6.2: ≈884 min for `B=1e13`).
### 4.5 Block 5: section cache, page groups, handle
* `secT2/3/4`: a list of `⌈NG/8⌉` values, each `prC.val.getD i 0` (or `prB` / `prA` when triples are
  in two halves) — i.e. the section sums (see `Psi14:1546-1580` and `sec3f` at `875e:1056`).
* `gs0 … gsNG-1`: `natK (groupStT (digG secV2 g) (digG secV3 g) (digG secV4 g) (KS+GK·g)
  (prev >>> (768·33)))`; `gsT := [gs0.val …]`; `gsV g := lk1 gsT g (groupStVal g)`
  (`Psi14:1733-1781`).
* `pageLitL g := forceNat (fun G => forceNat (fun i => pageOfM (quickSlice (digG secV2 G) 16
  (8176·i) 8192) … (stField (gsV G) i)) (g%32)) (g/32)` (`Psi14:1837`); `prepC pg k1 k2` builds the
  slot handle from `pageLitL` (`Psi14:15778`, `loC/upC`, `loD/upD` `:3114-3118`).

### 4.6 Block 6: rows and trees
Loop over the walk in steps of `SLOTS_PER_ROW = 64` slots:
```
for i in range(nrecords):
    a = A0 + i·64·SP
    b, u, v = row_end(a, l, h, 64)          # gen.py PART A (validated)
    code    = width-word of the 64 slots     # needs the page handle: §4.4/§2.2
    emit r<i> := make3 (prepC pageLitL) encD true 0x{code} 64 {a} {l} {h} {u} {v} (by decide)
    l, h = u, v
```
Then the trees (§5.2), the range lemmas and the public theorem (§5.4).

---

## 5. File layout, row format, composition trees, sizes

### 5.1 A link file is (in order, see `Psi14`)
1. 3 `Mathlib` imports + `import Conjectures.Cuts.<predecessor or tier handle>`;
2. `namespace PsiN` + opens;
3. `/-! PART 0a -/` constants (§4.1), tag bound, `/-! PART B -/` engine definitions;
4. `/-! L.1-L.11 -/` literal layer: bank parts/cells, sections cache, group states, masks, handle;
5. `/-! PART 0b / PART 4 -/` the **proof block** (P3 enclosure maths, P1 four-term identity,
   P2 walk soundness, P6a-e bank proofs) — copied verbatim from the template; ~880 KB of the file;
6. `/-! PART 3 -/` `cells3/recordCheck3/make3` (kernel entry points);
7. rows `r0 … r_{k-1}`, `wk0…`, `walk*`, `endState*`, `range*`, public theorem.

### 5.2 Composition trees (the `wk*` / `walk*` shape)
* `wk_j : Step a_j l_j h_j b_j u_j v_j` composes **32 consecutive rows** with a balanced binary
  `Step.comp` tree of depth 5 (the exact nesting is printed by `gen.py:emit_tree`; the last `wk` of a
  file takes the remainder, e.g. `875e`'s `wk31` = `(Step.comp r992.down r993.down)`).
* `walk*` composes the `wk`s the same way (32 `wk`s → depth 5), `875e:17521`, `eceaf:1337`.
* `theorem endState* : Holds B u v := (walk* endState).1`
* `theorem range* : RangeBoth a b := (walk* endState).2`
* if a file covers several sub-ranges: `theorem rangeXa : RangeBoth a m := (walkXa stYs).2` and
  `rangeX : RangeBoth m b` (see `eceaf:1265,1337`), exported in the public block.

### 5.3 Bytes (measured on accepted files; see `WALK-FORENSICS.md` §4)
* one `r` record text = `≈180 + n` bytes at `n` slots; `n=64` → 236-247 B **[measured]**;
* `wk`/`walk` tree overhead ≈ 4.2 B per record; `stB*` export theorems ~100 B each (only needed if the
  next file starts mid-tier);
* the fixed part (constants + engine + proof block) measured **962,661-1,019,472 B**;
* `make3`'s `n` is unbounded ⇒ bytes/slot can be driven from 3.86 (n=64) down to ~1.09 (n=2048).

### 5.4 Public theorem shape
The accepted atoms end with a statement over `ℕ` (`∀ x1 : ℕ, … |Σ vonMangoldt − x1| ≤ 0.94√x1`),
proved from `RangeBoth.comp` and `W11bLeaf.both` (the seed module's lemma), e.g. `875e`'s last 15
lines. The ℝ lift (`upperOfNat`) is inline in the assembly files; a reusable version is
`contrib/desk-index/references/interval-lift/interval_lift.lean` (`lift_nat_upper`, compiled exit 0,
51 s). New files should use `RangeBoth` (absolute value) only if their task statement is `|…|`; for a
one-sided task the walk's `enc_math`/`cell` give the corresponding one-sided `RangeBoth` directly
(`base.lean:17910` uses `RangeBoth`; the one-sided variant is what `d9f080`'s `upperOfNat` consumes).

---

## 6. The validated half: `gen.py` PART A

### 6.1 Exact formulas implemented (all from `Taska94` / `Task205278aa`, no floats)

```
D = 10^30; gridScale = 2^20; fracScale = 2^24; F = 2^24
loTwo = 693147180300000000000000000000 ; hiTwo = 693147180800000000000000000000
logIncLo(A,h) = let q=2A+h in 2D·h/q + 2D·h³/(3q³) + 2D·h⁵/(5q⁵)
logIncHi(A,h) = logIncLo(A,h) + 2D·h⁷/(7q⁵·4A(A+h)) + 4
tableEntry(v,k) = (v >>> 128k) &&& (2^128 − 1)
logBucketBounds(b,m,t) = ( b·loTwo + tableEntry(logLowTable, m−32) + logIncLo(m·2^b, t),
                           b·hiTwo + tableEntry(logHighTable, m−32) + logIncHi(m·2^b, t) )
rawBounds(n) = let b = log2(n)−5 in logBucketBounds b (n>>b) (n mod 2^b)
baseL(A) = fracScale·gridScale·(rawBounds A).1 / D        baseU(A) = ⌈fracScale·gridScale·(rawBounds A).2 / D⌉
slopeL(b,span) = (span<<46)/b                             slopeU(a,span) = ⌈(span<<46)/a⌉
ceilQuot(x,d) = (x+d−1)/d
addBounds a l h (t1,t2) = ( l + 6·(t1·(4·baseL a) + t2·slopeL(a+SP,96))/F,
                            h + ceilQuot(6·(t1·(4·baseU a) + (t2+t1)·slopeU(a,96)), F) )
bins a j = #{n : a+96j < n ≤ a+96(j+1), 562-rough}
```
`logLowTable` / `logHighTable` are the two 32×128-bit hex literals at `Taska94:3658/:3660`
(`gen.py` extracts them programmatically — do not retype them: one wrong hex digit silently changes
`baseL` in the last ~30 bits and breaks the row check).

### 6.2 Cost measurement of the *missing* half (bank literal layer) — the number that matters
Compiling only the literal layer of the **smallest** link (`875e` lines 1-1682; `pCap4 = 532,864,747`)
took **1591 s = 26.5 min, exit 0, olean 424,207,056 B, peak RSS ≈6.2 GB** on opi-4p (single run, see
`WALK-FORENSICS.md` §4.1). Cost is ~linear in `pCap4` ⇒ ≈88 min for Psi14's cap, ≈280 min for
`B = 3.1623e12`, ≈884 min for `B = 1e13`. Plan for **one attempt per tier**, with the generator
validated on small caps first.

### 6.3 Validation (run: `python3 gen.py validate`)

```
[875e r0] a=100000612368 -> b=100201938960 u=OK v=OK  ALL-OK
[875e r1] a=100201938960 -> b=100403265552 u=OK v=OK  ALL-OK
[Psi14 r0] a=500001947664 -> b=500203274256 u=OK v=OK  ALL-OK
[Psi14 r1] a=500203274256 -> b=500404600848 u=OK v=OK  ALL-OK
```
The expected literals are hard-coded in `gen.py:ACCEPTED` from
`875e:16462/16463` and `Psi14:16067/16068`; the `(u,v)` match **exactly** (they are 66-bit numbers, so
a match means every digit of `baseL/baseU/slope/ceilQuot/bins` agrees with the kernel). Runtime 12.5 s
for 4 rows. **This is the proof that the row half of the generator is recovered.**

---

## 7. Playbook after the cut channel reopens — `[1e12, 1e13]`

### 7.1 Constraints (measured/derived; see `WALK-FORENSICS.md` §5)
* file ≤ 2,097,152 B (`proof_blob.py:9`, `prepare_proof.py:141`);
* source-only verification: compile ≤60 min (`verify_proof.py:25`), kernel replay ≤20 min (`:26`);
* **closure rule**: a normal proof file may reach ≤ **16 outside modules** (`outside-guard.mjs:170`
  `MAX_OUTSIDE = 16`); an **assembly** file gets `(MAX_OUTSIDE+1)·(#listed)` (`outside-guard.mjs:300`)
  i.e. the limit scales with the number of listed premises ⇒ multi-file assembly is legal;
* largest accepted single file: **79,552 slot checks** (`Taskeceaf`, 1,243 records);
* one slot = 3,145,728 of x; one 64-slot record = 201,326,592 of x; rows are ~300 KB for 1,243 records.

### 7.2 Sizing
| task | width | slots | files @79.5k | top cut needed |
|---|---:|---:|---:|---|
| `59e1c58c…` `[1e12, 1e12√10]` | 2.1623e12 | 687,370 | **9** | 9 leaves + handle; a 3-ary cut tree of depth 2 |
| `cae381bd…` `[1e12√10, 1e13]` | 6.8377e12 | 2,173,653 | 28 | needs its own cut (28 > 16 closure) |
| parent `319c8c9c…` `[1e12,1e13]` | 9.0e12 | 2,861,023 | 36 | 36 leaves > 16 ⇒ 3-way top cut |

A piece at the kernel ceiling is 2.5025e11 wide (1,243 records, ~300 KB of rows).

### 7.3 Concrete plan for the parent (36 leaves)
1. top cut `[1e12,1e13]` → 3 premises: `[1e12, 4.0e12]`, `[4.0e12, 7.0e12]`, `[7.0e12, 1e13]`
   (12 leaves each, closure 12 ≤16 ⇒ assembly of the parent lists 3 premises, limit 17·3=51 ✓);
2. cut each premise → 4 premises → 3 premises (4×3 = 12 leaves) — 2 cut rounds;
3. **tier handles** (one per contiguous key-window): a tier handle is a full atom with the tier's
   `B_tier` and `pCap4 = ⌊B_tier/563⌋`, it proves its first 1,243 records and exports the machinery;
   every later leaf file of that tier imports only the tier handle (closure ≤ 8) and adds 1,243
   records. The tier handle's `B` must be the tier end (`scaled_psi4` is stated with that `B`).
   Per-tier local literal-layer cost (§6.2): 88 min (1e12 tier) … 884 min (1e13 tier) — this is the
   single largest one-off cost of the whole programme.
4. **assembly files** (one per cut node): `import` the node's premises; combine with
   `RangeBoth.comp`/`Step.comp`; lift once with `lift_nat_upper` (`interval-lift`); 20-60 lines.
   Sizes are trivial (< 10 KB); the only budget that matters is the scaled closure limit;
5. **leaf file sizes**: 1,243 records × 247 B ≈ 300 KB of rows + `wk`/exports ≈ 340 KB (measured),
   plus the tier handle's fixed ≈1.0 MB for the handle file itself; all ≪ 2 MiB.
6. **Do not** try to compress below one file per 1,243 records with `n > 64`: it saves bytes that are
   not scarce and does not reduce the kernel slot work (the 20-min replay budget).

### 7.4 Order of work (each step is independently verifiable)
1. write `gen.py` PART B (bank chunking) and reproduce **one existing cell** of `875e` byte-for-byte
   from the sieve (e.g. `pc5`, 21,247,036 digits); this is the gate for everything else;
2. generate a *small* new link with a cap only slightly above Psi14's (e.g. `B = 1.01e12`,
   `pCap4 = 1,794,000,000`): one tier handle + 4 row files, compile, and prove `RangeBoth 1e12 1.01e12`;
3. only then attempt the `[1e12,3.16e12]` tier (9 files, ~280 min literal layer + ~9×~1 h rows);
4. `[3.16e12,1e13]` tier last (884 min literal layer).

---

## 8. Bit-exactness checklist (every item has bitten us / is structurally dangerous)

1. **All arithmetic is ℕ**: `Nat.sub` truncates (`nsub` in `gen.py`), `Nat.div` floors, `Nat.log2`
   floors. Never use floats in the data path. `Real` appears only in `accum`/`RangeBoth`.
2. **`rawBounds` bucket**: `b = log2(n) − 5`, `m = n >> b ∈ [32,64)`, `t = n mod 2^b`;
   `tableEntry(logLowTable, m−32)` — the index is `m−32`, not `m`.
3. **The two 32×128 tables** must be copied programmatically (`gen.py` extracts them from
   `Taska94:3658/:3660`); a single hex digit changes `baseL` late bits.
4. **`ceilQuot` vs `div`**: `baseU`, `h`-update, and `slopeU` use `⌈·⌉`; the `l`-update uses `⌊·⌋`.
5. **`SP = 3145728`, `96` in `addBounds`'s slopes, `F = 2^24`** — three different constants that read
   alike; `slopeL (a+3145728) 96` in the `l` update but `slopeU a 96` in the `h` update.
6. **`bins` block geometry**: block `j` is `(a+96j, a+96(j+1)]` (open-left, closed-right); the slot
   is `(a, a+3145728]`; `a % 6 = 0` is required (sieve word geometry) — `make3`'s `hb` enforces it.
7. **the guards use truncated subtraction** (`8·(h'+PAD) − lo + 95` then `/96`) — if the handle value
   exceeds `8·(h'+PAD)`, the check flips; never reorder.
8. **`ROUND-ROBIN` literals**: `natK`/`listK` are *elaboration-time* `decide +kernel` computations.
   The source contains an expression, not a number; the numeral ends up in the `.olean` (a 424 MB
   olean for a 136 KB source was measured). Editing an expression re-runs the whole computation.
9. **`secT2/3/4` is a cache, not data**: `secV2 s = lk1 secT2 s (sec2 s)`; the value of
   `sec2/3/4` is only valid for keys `< WN`, and `WN = NG·GK + 16` is exact.
10. **`n` in `make3` is unbounded, `code` is 4 bits per slot**: for `n > 64` the width word has `n`
    nibbles; `pickW code i` reads nibble `i`, so the emitted hex literal must have exactly `n` digits.
11. **`tight4`/`powTop_spec` cap the template at `B < 2^40`** — do not reuse the proof text above it
    (§3.1).
12. **`B` must be `≥ 563·pCap4`**: every extension needs new caps = new bank; the identity's `trim_*`
    lemmas are exact (`n < (cap+1)·563^k`).

---

## 9. Line-number appendix (all files are in `src/`)

| what | 875e (Psi12) | 9517ac (Psi13) | 7009fae2 (Psi14) |
|---|---|---|---|
| `A0,B,caps,K0,K1,SPAN` | 19-33 | 18-32 | 18-32 |
| engine block (bins…pageOf) | 121-980 | same | 590-980 |
| `bankSlice := sumSeg … 7 m` | 401 | 400 | 400 |
| `bankPart` / `foldLit` / `unfO` | 679 / 687 / 668 | | |
| `secOff/secLen/sec2/3/4` | 831-837 | 918-924 | 918-924 |
| `vals2/3/4` | ~822-830 | ~909-914 | 911-914 |
| `secT2/3/4` list | 1350/1477/1524 | 1451/1562/1613 | 1546/1661/1715 |
| `secV2/3/4` | 1360/1487/1534 | 1457/1568/1619 | 1553/1668/1722 |
| `pageOfM` / `pageLitL` | — / 1674 | — / 1721 | 1828 / 1837 |
| `prepP/loP/upP` | 893-910 | | 980-999 |
| `prepC/loC/upC` | — | — | 15778-15800 |
| `gs0…gsT/gsV` | 1543-1618 | | 1733-1781 |
| `cells/cell3a/cell3b/loD/upD` | 2333-2385 / — | | 2496-2548 / 3114-3140 |
| `make3` | 3050 | 3097 | 3213 |
| engine proof block PART 0b/4 | 1690-16460 | | |
| first row / `walk*` / `endState` | r0@16462 / 17521 / 17525 | | r0@16067 |
| atom tail (public theorem) | last ~200 lines | | 16300+ |

Layer-1 line numbers (`Taska94d632967570e9e5d4aeac8.lean`): `D` 111, `St` 119, `guardUp` 143,
`guardLow` 150, `blockStep` 157, `Encl` 1281, `Step` 1800, `loTwo/hiTwo` 3625/3626,
`tableEntry` 3662, `logLowTable/logHighTable` 3658/3660, `gridScale` 3697, `rawBounds` 3699,
`tagOK` 3708, `tightOK` 3747, `anchor/top` 8107/8112, `RangeBoth` 8117, `guardConstSq` 8137,
`roomCheckUp/Lo` 8141/8147, `fracScale/ceilQuot/baseL/baseU` 8248-8251.
Layer-2 (`Task205278aa2a17617033c3bd76.lean`, a.k.a. `.cache/r5/base.lean`): `F` 5607,
`Holds` 17908, `Step` 17910, `sieve` 4403, `bits32` 18473, `addBounds` 18543, `mass` 19146,
`fastBits` 19249, `slopeL/slopeU` 18157/18158, `W11bLeaf.both` 21446.
