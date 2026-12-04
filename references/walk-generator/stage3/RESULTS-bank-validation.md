# Bank layer validation results (2026-12-04)

## 1. Our bank histogram H (independent computation)
`stage3/bank_hist.py <pCap4>`: segmented 562-rough sieve + bit-exact `tg` (validated against the
Lean formula on all regimes) -> `H_<pcap>.npy` (int32, index = absolute tag) + `atoms_<pcap>.npz`
(n, tag).  For pCap4 = 532,864,747 (Task875e):
- atoms = **47,285,266**; max digit = 9; runtime **194 s**; H top tag = 337,117,657.

## 2. Semantic validation of ALL 11 bank cells of Task875e  (stage3/validate_bank.py)
For every part of every cell: build J from OUR atoms, run the exact `bankPart` (ported), check all
kernel conditions (`dl`, `dh`, `ok`, unfold round-trip, carry), decode, compare with H slice.

```
cell  5: parts=  5 units=   9 bad=0  OK     cell 11: parts= 16 units=  31 bad=0  OK
cell  6: parts=  4 units=  30 bad=0  OK     cell 12: parts= 15 units=  30 bad=0  OK
cell  7: parts=  3 units=  93 bad=0  OK     cell 13: parts= 16 units=  31 bad=0  OK
cell  8: parts=  2 units=  30 bad=0  OK     cell 14: parts= 16 units=  42 bad=0  OK
cell  9: parts=  2 units=  29 bad=0  OK     cell 15: parts= 38 units= 114 bad=0  OK
cell 10: parts= 12 units=  30 bad=0  OK
ALL CELLS OK
```
This covers **all four leaf types** (`rowLeaf`, `leafS`, `blockL`, `leafW`) and all cell shapes.
Consequence: our `H` and our `tg` are consistent with the accepted file's declared bank structure
(any error in tag or histogram would break `dl/dh/ok` or the digit comparison).

## 3. KEY FINDING: the part partition is a free choice, not a semantic requirement
The accepted generator's exact cut rule is a kernel-speed choice (it differs per cell; e.g. cell 5
parts have integer ratios 1.5/1.33/1.5/1.5/1.22 while cell 8's first part spans 2.62x).  Soundness
comes from the per-part `IsBank`/`bankPart` lemmas + the kernel-checked conditions, so **our
generator may use its own partition** as long as: (i) cuts are at leaf-unit boundaries; (ii)
`a_i = tg(t_{i-1}+1) - 1` for i>=1, `a_0` = cell start (grid), last part ends at cell end;
(iii) the last part's J stops at the last atom with tag < cell end; (iv) everything is validated by
the same emulation we just ran (`bankPart` conditions + decoded digits == H slice).

## 4. New work item discovered: the per-cell PROOF SCRIPTS must also be generated
The literal declarations are only half of the file: each cell needs
`bp<cell>_<i>_pos : 1 <= bp..val := by decide +kernel` (per part), then
`pc<cell>_eq : pc = bankSlice (cellStart) CW := by` built from the generic lemmas
`p6f_row/p6f_jn/p6f_hi/p6f_up/p6f_bottom/p6f_mid/p6f_last/p6f_cat` (see 875e:12633-12665 for cell 5,
12633+ for the 38-part cell 15), then `pck_pos`, `pcv_eq := (cell_of pck.sound pck_pos).trans pc_eq`.
These are mechanical from our partition data (unit integer bounds, a/n/c/h/cy per part) and are the
remaining thing our emitter must produce.
