module

public import Growth1324.Lower.Data.Facts.Constants.RedRoot.SmallShapes
public import Growth1324.Lower.Data.Facts.Constants.RedRoot.MissingEntries
public import Growth1324.Lower.Data.Facts.Constants.RedRoot.WholeEntries.Part000
public import Growth1324.Lower.Data.Facts.Constants.RedRoot.WholeEntries.Part001
public import Growth1324.Lower.Data.Facts.Constants.RedRoot.WholeEntries.Part002
public import Growth1324.Lower.Data.Facts.Constants.RedRoot.WholeEntries.Part003

/-! # The whole table `whole` at the red root

No kernel evaluation happens here. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det

theorem red_whole : wholeOk 19 (rootFrame 19) redKit = true :=
  whole_all Stage.red_dead (Stage.wholeAt_of Stage.red_shapes Stage.red_whole2)
    (Stage.wholeAt_of Stage.red_shapes Stage.red_whole3) (Stage.wholeAt_of Stage.red_shapes Stage.red_whole4)
    (Stage.wholeAt_of Stage.red_shapes Stage.red_whole5)

end Domino.Motif.Eight.Arith.Pack
