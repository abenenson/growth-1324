import Growth1324.Upper.Check.Rows.Windows.PacketFiles
import Growth1324.Upper.Data.Facts.Rows.Chunks.Part191

/-! Rows 195584 to 196607, window 191 of the windows 0 to 383, for the complete record files. The chunks that the rows were tested
on are compared with those of the files, and the four facts about each row follow. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Facts.Part191
open Growth1324.Upper.Check.Rows.Windows
set_option maxRecDepth 100000

/-- The chunks that these rows read are those of the record files. -/
theorem same_chunks : sameChunks packetFiles (filesOf Rows.Part191.chunks) Rows.Part191.numbers = true := by
  decide +kernel

/-- **Every row from 195584 to 196607** is served, passes both halves and keeps the index law. -/
theorem facts : WindowFacts 191 :=
  window_facts same_chunks (by decide +kernel) Rows.Part191.rows rfl (.inr rfl)

end Growth1324.Upper.Data.RowWindows.Facts.Part191
