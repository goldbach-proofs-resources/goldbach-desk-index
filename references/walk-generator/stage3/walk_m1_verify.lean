import Scratch.walk_m1_cell5

namespace Psi12

/-! our kernel-computed cell-5 literals vs the accepted file's literals -/
example : qbp5_0.val = bp5_0.val := by decide +kernel
example : qbp5_1.val = bp5_1.val := by decide +kernel
example : qbp5_2.val = bp5_2.val := by decide +kernel
example : qbp5_3.val = bp5_3.val := by decide +kernel
example : qbp5_4.val = bp5_4.val := by decide +kernel
example : qpc5 = pc5 := by decide +kernel
example : qpck5.val = pck5.val := by decide +kernel
example : qpcv5 = pcv5 := by decide +kernel

end Psi12
