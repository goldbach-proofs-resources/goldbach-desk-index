# SPLIT-FEASIBILITY — splitting one bank cell across files, part by part (M3a)

Question: can the *parts* of one bank cell (`bp<c>_<i>`), which currently live in one generated
module, be compiled in **two separate modules** (file2 importing file1) so that each module's
kernel peak stays below the machine's limit, while the cell's `pc`/`pck`/`pcv` are later
assembled from them?

**Verdict: YES.**  All three requirements hold; no change to `bankPart` semantics is needed.
The only new plumbing is (i) the split point's `cin` must reference the previous module's last
`bp`, and (ii) the per-part proof chain must be exported/imported at the split point (or the
conditional `pc*_eq` chain deferred to the assembly, which is what M3b/M3c do first).

## (a) `cin` can be referenced across files — YES

Definition (equal in 875e and in our emitted modules), `Task875e:1075-1081`:
```
noncomputable def bp5_0 := natK (bankPart (tree rowLeaf 0 2) 106235180 431712 0 16 26982 false true true)
noncomputable def bp5_1 := natK (bankPart (tree rowLeaf 0 3) ... (partC bp5_0.val 26982) ...)
```
`cin` is just `(partC bp<c>_<i-1>.val h_{i-1})` — a term mentioning the previous `bp`'s value.
`partC` is a **pure projection** (`Task875e:674`: `partC l h = (l >>> 16h) &&& 65535`), and
`bp<c>_<i-1>` is a `noncomputable def` whose value is a numeral computed by `natK`
(`Task875e:1004-1009`).  A module that `import`s the previous one can use `partC bp...val h`
directly; the kernel reduces the imported def to its stored numeral (an olean constant) and
applies the projection — no re-evaluation of the previous part's leaf histograms.
The generator's data check already verifies the carry chain numerically
(`partC(prev_L, prev_h) == cy`), see `stage3/gencell.py::check_cell`.

## (b) `catP` only depends on the segment values — YES

`Task875e:687`: `noncomputable def catP (x y s : ℕ) : ℕ := Nat.add x (Nat.shiftLeft y s)` — a pure
binary concatenation of two digit strings; the cell is
```
pc<c> := (catP (catP seg0 seg1 s1) (catP seg2 ... ) ...)
seg_i := unfO c_i h_i (partO bp<c>_<i>.val h_i)        (Task875e:1080-1081)
```
Every `seg_i` depends only on part `i`'s own literal and fold parameters; no cell-wide context
is needed.  The assembly module therefore reproduces exactly the same `catP` tree from the
imported `bp` values.  The shift `s` at a node is `16 * (sum of the n of its left subtree)`
(`Task875e:1081`, and our `gen.emit_catp`).

## (c) `dl` / `dh` / `ok` across the split — UNCHANGED

Per part (`bankPart` arguments, `Task875e:679`):
* `dl = (i > 0)`: "no digit of J below a" — a property of part `i`'s own `J` and `a`; for the
  first part of file2 the value is still `true` (it is not the first part of the cell), and the
  proof uses `p6f_up`/`p6f_mid`, not `p6f_lo`.
* `dh = (i < last)`: unchanged by where the file boundary is; the last part of file1 keeps
  `dh = true` (it is not the last part of the cell) — its `cy` carries into file2 through `cin`.
* `ok`: only part 0 (`Nat.blt (succ (tg lo)) cellStart)` when `lo > 384`), the cell's last part
  (`Nat.ble (succ cellEnd) (tg (succ J.hi))`), and `true` for the *bank's* last cell (13).
  None of these depends on the file layout — the generator's part data is computed for the
  whole cell and then sliced.

So a split point `k` only affects the *cin source* of part `k+1` (now `partC` of the imported
part `k`) and the *proof chain* (the exported `F_k = (digits, below)` statement), not the
definitions.

## Split points (chosen by the integer range a module's leaves enumerate)

The kernel cost is driven by the leaves a module evaluates (`wordH`/`pageH`/`leafS`/`rowLeaf`),
i.e. the union of its parts' integer ranges.  Balance the two halves by that span:

| cell | window (tags) | parts | integer span per part (e9) | split after | halves (e9) |
|---|---|---|---|---|---|
| 9  | [239,073,291, 265,636,990) | 8 | ~0.003 total (leafS) | part 4 | 0.0015 / 0.0015 |
| 12 | [318,764,388, 345,328,087) | 7 | 0.050 0.060 0.075 0.094 0.123 0.154 0.138 | part 4 | 0.403 / 0.293 |
| 13 | [345,328,087, 371,891,786) | 5 | 0.233 0.296 0.374 0.022 0.001 | part 1 | 0.528 / 0.397 |

(cell 15 of the accepted file is irrelevant here; the numbers are from the tier's canonical
unit list with `CW = 26,563,699`.)

## What could still block (and how M3b resolves it)

1. **Imported-literal reduction cost**: the split file's `natK` elaborates `bankPart ... cin ...`
   where `cin` mentions an imported numeral.  If reducing that projection were expensive, the
   second module's peak would not drop.  M3b measures it on cell 9.
2. **The proof chain at the split point**: the cell's `pc*_eq` needs `F_k`'s "below" statement in
   file2.  M3b/M3c first compile the *literal layer* only (`bp*_pos`), and the assembly's value
   identity is proved by `decide +kernel` against the single-file `pc` (cell 9 has one in
   `walk_smalltier_bankB1a.olean`).  The conditional `pc*_eq` chain can then be replayed in the
   assembly from the two modules' exported `F` theorems (the hypothesis pack is the same in both
   files, so the exported conditional theorem can be applied to the assembly's own pack).

## Deliverables of this feasibility step

* `stage3/gensplit.py` — emits the two part modules + the assembly for one cell.
* `SPLIT-FEASIBILITY.md` (this file).
