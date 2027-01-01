module

public import Growth1324.Upper.Equations.Meaning.Slots

@[expose] public section

/-! # The masks for at most nine vertices

The kernel runs the copies, the network and the block moves of `layout9` once on the field numbers and compares the
result with the table of the forests. -/

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Growth1324.Upper

theorem layout9_ok : layoutOK Table.layout9 14 10 = true := by decide +kernel

theorem layout9_0 : levelOK Table.layout9 14 10 0 = true := by decide +kernel
theorem layout9_1 : levelOK Table.layout9 14 10 1 = true := by decide +kernel
theorem layout9_2 : levelOK Table.layout9 14 10 2 = true := by decide +kernel
theorem layout9_3 : levelOK Table.layout9 14 10 3 = true := by decide +kernel
theorem layout9_4 : levelOK Table.layout9 14 10 4 = true := by decide +kernel
theorem layout9_5 : levelOK Table.layout9 14 10 5 = true := by decide +kernel
theorem layout9_6 : levelOK Table.layout9 14 10 6 = true := by decide +kernel
theorem layout9_7 : levelOK Table.layout9 14 10 7 = true := by decide +kernel
theorem layout9_8 : levelOK Table.layout9 14 10 8 = true := by decide +kernel

end Growth1324.Upper
