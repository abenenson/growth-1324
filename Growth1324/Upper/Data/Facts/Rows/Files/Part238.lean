import Growth1324.Upper.Check.Rows.Windows.PacketFiles
import Growth1324.Upper.Data.Facts.Rows.Chunks.Part238

/-! Rows 243712 to 244735, window 238 of the windows 0 to 383, for the complete record files. The chunks that the rows were tested
on are compared with those of the files, and the four facts about each row follow. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Facts.Part238
open Growth1324.Upper.Check.Rows.Windows
set_option maxRecDepth 100000

/-- The chunks that these rows read are those of the record files. -/
theorem same_chunks : sameChunks packetFiles (filesOf Rows.Part238.chunks) Rows.Part238.numbers = true := by
  decide +kernel

/-- **Every row from 243712 to 244735** is served, passes both halves and keeps the index law. -/
theorem facts : WindowFacts 238 :=
  window_facts same_chunks (by decide +kernel) Rows.Part238.rows rfl (.inr rfl)

end Growth1324.Upper.Data.RowWindows.Facts.Part238
