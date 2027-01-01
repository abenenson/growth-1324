module

public import Growth1324.Upper.Equations.Meaning.Slots

@[expose] public section

/-! # The masks for at most eight vertices

The kernel runs the copies, the network and the block moves of `layout8` once on the field numbers and compares the
result with the table of the forests. -/

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Growth1324.Upper

theorem layout8_ok : layoutOK Table.layout8 12 9 = true := by decide +kernel

theorem layout8_0 : levelOK Table.layout8 12 9 0 = true := by decide +kernel
theorem layout8_1 : levelOK Table.layout8 12 9 1 = true := by decide +kernel
theorem layout8_2 : levelOK Table.layout8 12 9 2 = true := by decide +kernel
theorem layout8_3 : levelOK Table.layout8 12 9 3 = true := by decide +kernel
theorem layout8_4 : levelOK Table.layout8 12 9 4 = true := by decide +kernel
theorem layout8_5 : levelOK Table.layout8 12 9 5 = true := by decide +kernel
theorem layout8_6 : levelOK Table.layout8 12 9 6 = true := by decide +kernel
theorem layout8_7 : levelOK Table.layout8 12 9 7 = true := by decide +kernel

end Growth1324.Upper
