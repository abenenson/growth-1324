import Growth1324.Upper.Check.Production.Join.BoundFromWindows
import Growth1324.Upper.Data.Facts.Rows.Files.Table

/-! `bound_of_windows` and `present_of_windows` at the facts of all 384 row windows. Nothing is a premise here. -/

namespace RealTables
open PacketJoin (real)

/-- The upper bound, with every window in place. -/
theorem bound_applied : StanleyWilf.Bound 12 :=
  bound_of_windows Growth1324.Upper.Data.RowWindows.Facts.upto384

/-- The data that `PacketJoin.Present` lists are stored, with every window in place. -/
theorem present_applied : PacketJoin.Present (real Y) :=
  present_of_windows Growth1324.Upper.Data.RowWindows.Facts.upto384

end RealTables
