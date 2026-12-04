# M4 prototype — one plan product, measured (2026-12-05 01:20Z)

File: `Scratch/walk_m4_proto.lean` (81 lines, guard OK).  It imports the compiled bank modules
(`walk_smalltier_bankA` = cells 4..8, `walk_smalltier_bankB1a` = cells 9..11,
`walk_split12_asm` = cell 12), copies the accepted product layer (`hiMask`, `selMask`, `dsum`,
`certOK`, `pfull`, `pwin` — 875e B.4, verbatim), and evaluates **one product of the real
worst-case size** modelled on 875e's `v2_0`:

```
left  = PsiB48.pcv5        cell 5 digits  = tags [5CW, 6CW)     (CW digits,   ~563 atoms)
right = PsiB911.pcv11 ++ WN digits of PsiB12.pcv12s
                           = tags [11CW, 12CW+WN)               (CW + WN digits)
m4prod = pwin mhi msel m4left m4right CW 0 WN 1     -- window = digits [CW, CW+WN) = [KS, KS+WN)
theorem m4prod_pos : 1 ≤ m4prod := by decide +kernel
```

## Measured (single process, relaxed watchdog, 60 min cap)

```
EXIT=0   ELAPSED=49 s   PEAK_RSS = 6,685,432 KB (6.69 GB)   PEAK_SWAP = 5,683 MB
available at start 8255 MB
```
(For comparison: the M2-lite compile of three whole bank cells was 81 s / 5.51 GB; a bank module
210-237 s / 6-8 GB.  So **one product ≈ 49 s including the imports**, i.e. the multiplication +
certificate + window + kernel decision is *cheap* — well below the red lines ≲5 min / ≲8 GB.)

**Conclusion: the product literal layer is affordable.**  13 products at this size ≈ 3-5 min of
kernel time; the M4c budget is dominated instead by the section/page/group layer, the 50-row walk
and the adaptation of the 15.8k-line proof body.

## Two findings that constrain the plan (M4b)

1. **The certificate binds the left slice's sparsity.**  A first prototype with
   `left = PsiB48.pcv6` (cell 6, ~2.2e3 atoms) gave `m4prod = 0` (`1 ≤ m4prod` decided *false*):
   the product's digits exceeded `2^12`, so `certOK` failed.  With cell 5 (~5.6e2 atoms) it
   passed.  So for pairs the left pieces must be **low-tag cells with few atoms** (roughly
   `#left atoms × max right digit < 4096`); the accepted 875e plan uses exactly such pieces
   (its `v2_0` left = cell 5, 144 atoms; measured product max digit 355 — verified in Python on
   the accepted H).
2. **The plan needs bank digits up to `tg pCap4 = 357,483,799`, but our compiled bank ends at
   `13·CW = 345,328,087`.**  `PlanOK` requires the sum window `[KS, KS+WN) = [451,582,883,
   463,879,603)` to be covered: with `U0 = TA = 4·CW` the first left piece `[4CW,5CW)` forces
   `b ≥ KS+WN − 4CW = 357,624,807`, i.e. right-slice tags *above* our last compiled cell.  So
   **M4c needs (at least parts 0..2 of) cell 13**, whose data are `walk_split13_m0..m2` — and
   those are exactly the modules that were killed at swap 20 GB (0.233e9 integers for parts 0-1).
   Options: (a) 16 GB machine, or (b) try **single-part** cell-13 modules (spans 0.110-0.198e9
   integers, est. swap 10-15 GB — the failed attempt was 2 parts/0.233e9): this is a new,
   concrete option that the part-chain makes possible, but it touches cell 13, so it needs the
   lead's decision.

## What the prototype establishes for the schedule

* product layer: **green**, 49 s / 6.69 GB (13 products ⇒ ~3-5 min, peak similar);
* M4b (plan synthesis) must add the certificate constraint to the search; still 1-day work;
* M4c is **blocked on the bank range** (tags 345.3..357.5 M), i.e. on cell 13 —
  either the 16 GB machine or the single-part chain experiment.
