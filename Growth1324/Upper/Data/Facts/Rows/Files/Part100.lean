import Growth1324.Upper.Check.Rows.Windows.PacketFiles
import Growth1324.Upper.Data.Facts.Rows.Chunks.Part100

/-! Rows 102400 to 103423, window 100 of the windows 0 to 383, for the complete record files. The chunks that the rows were tested
on are compared with those of the files, and the four facts about each row follow. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Facts.Part100
open Growth1324.Upper.Check.Rows.Windows
set_option maxRecDepth 100000

/-- The chunks that these rows read are those of the record files. -/
theorem same_chunks : sameChunks packetFiles (filesOf Rows.Part100.chunks) Rows.Part100.numbers = true := by
  decide +kernel

/-- **Every row from 102400 to 103423** is served, passes both halves and keeps the index law. -/
theorem facts : WindowFacts 100 :=
  window_facts same_chunks (by decide +kernel) Rows.Part100.rows rfl (.inr rfl)

end Growth1324.Upper.Data.RowWindows.Facts.Part100
