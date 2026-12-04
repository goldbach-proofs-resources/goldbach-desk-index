import Scratch.walk_smalltier_bankA
import Scratch.walk_smalltier_bankB1a
import Scratch.walk_split12_asm

/- Coverage of the tier `pCap4 = 1,793,966,429`: the bank cells 4..12 (9 of the 10 cells,
90 percent of the bank digits) have their whole literal layer computed and checked by the
kernel, cell by cell, in independent modules (their engines live in separate namespaces so
that one file can load all of them).  Cell 13 needs a bigger machine (see ROADMAP 2.4). -/
namespace PsiAll

theorem cells4_12_pos :
  (1 ≤ PsiB48.pck4.val) ∧ (1 ≤ PsiB48.pck5.val) ∧ (1 ≤ PsiB48.pck6.val) ∧ (1 ≤ PsiB48.pck7.val) ∧ (1 ≤ PsiB48.pck8.val) ∧ (1 ≤ PsiB911.pck9.val) ∧ (1 ≤ PsiB911.pck10.val) ∧ (1 ≤ PsiB911.pck11.val) ∧ (1 ≤ PsiB12.pck12s.val) :=
  ⟨PsiB48.pck4_pos, PsiB48.pck5_pos, PsiB48.pck6_pos, PsiB48.pck7_pos, PsiB48.pck8_pos, PsiB911.pck9_pos, PsiB911.pck10_pos, PsiB911.pck11_pos, PsiB12.pck12s_pos⟩

end PsiAll
