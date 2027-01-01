module

public import Growth1324.Upper.Equations.Meaning.Prices

@[expose] public section

/-! # The masks for survival and for the prices

The kernel runs the moves to the forests with a new first root and the moves for the prices once on the field numbers,
and compares the results, the masks and the digits of the prices with the table of the forests. -/

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Growth1324.Upper

theorem marks_0 : marksOK Table.layout9 13 10 0 = true := by decide +kernel
theorem marks_1 : marksOK Table.layout9 13 10 1 = true := by decide +kernel
theorem marks_2 : marksOK Table.layout9 13 10 2 = true := by decide +kernel
theorem marks_3 : marksOK Table.layout9 13 10 3 = true := by decide +kernel
theorem marks_4 : marksOK Table.layout9 13 10 4 = true := by decide +kernel
theorem marks_5 : marksOK Table.layout9 13 10 5 = true := by decide +kernel
theorem marks_6 : marksOK Table.layout9 13 10 6 = true := by decide +kernel
theorem marks_7 : marksOK Table.layout9 13 10 7 = true := by decide +kernel
theorem marks_8 : marksOK Table.layout9 13 10 8 = true := by decide +kernel

theorem prices_ok : pricesOK Table.prices 13 10 Table.givenR.get = true := by decide +kernel

end Growth1324.Upper
