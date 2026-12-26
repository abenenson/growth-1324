module

public import Growth1324.Lower.Data.Facts.Constants.UndepthedZero.SmallShapes
public import Growth1324.Lower.Data.Facts.Constants.UndepthedZero.MissingEntries
public import Growth1324.Lower.Data.Facts.Constants.UndepthedZero.WholeEntries.Part000
public import Growth1324.Lower.Data.Facts.Constants.UndepthedZero.WholeEntries.Part001
public import Growth1324.Lower.Data.Facts.Constants.UndepthedZero.WholeEntries.Part002
public import Growth1324.Lower.Data.Facts.Constants.UndepthedZero.WholeEntries.Part003

/-! # The whole table `whole` at the zero of the undepthed divisor

No kernel evaluation happens here. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det

theorem flat_whole : wholeOk 19 flatF flatKit = true :=
  whole_all Stage.flat_dead (Stage.wholeAt_of Stage.flat_shapes Stage.flat_whole2)
    (Stage.wholeAt_of Stage.flat_shapes Stage.flat_whole3) (Stage.wholeAt_of Stage.flat_shapes Stage.flat_whole4)
    (Stage.wholeAt_of Stage.flat_shapes Stage.flat_whole5)

end Domino.Motif.Eight.Arith.Pack
