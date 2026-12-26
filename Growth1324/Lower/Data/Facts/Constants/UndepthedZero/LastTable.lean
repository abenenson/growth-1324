module

public import Growth1324.Lower.Data.Facts.Constants.UndepthedZero.SmallShapes
public import Growth1324.Lower.Data.Facts.Constants.UndepthedZero.EmptyLabel
public import Growth1324.Lower.Data.Facts.Constants.UndepthedZero.MissingEntries
public import Growth1324.Lower.Data.Facts.Constants.UndepthedZero.LastEntries.Part000
public import Growth1324.Lower.Data.Facts.Constants.UndepthedZero.LastEntries.Part001
public import Growth1324.Lower.Data.Facts.Constants.UndepthedZero.LastEntries.Part002
public import Growth1324.Lower.Data.Facts.Constants.UndepthedZero.LastEntries.Part003
public import Growth1324.Lower.Data.Facts.Constants.UndepthedZero.LastEntries.Part004

/-! # The empty label and the whole table `last` at the zero of the undepthed divisor

No kernel evaluation happens here. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det

theorem flat_unit : unitOk 19 flatF flatKit = true := Stage.flat_unit

theorem flat_last : lastOk 19 flatF flatKit = true :=
  last_all Stage.flat_dead (Stage.lastAt_of Stage.flat_shapes Stage.flat_last1)
    (Stage.lastAt_of Stage.flat_shapes Stage.flat_last2) (Stage.lastAt_of Stage.flat_shapes Stage.flat_last3)
    (Stage.lastAt_of Stage.flat_shapes Stage.flat_last4) (Stage.lastAt_of Stage.flat_shapes Stage.flat_last5)

end Domino.Motif.Eight.Arith.Pack
