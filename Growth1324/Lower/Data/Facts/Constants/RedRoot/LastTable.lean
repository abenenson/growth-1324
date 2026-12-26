module

public import Growth1324.Lower.Data.Facts.Constants.RedRoot.SmallShapes
public import Growth1324.Lower.Data.Facts.Constants.RedRoot.EmptyLabel
public import Growth1324.Lower.Data.Facts.Constants.RedRoot.MissingEntries
public import Growth1324.Lower.Data.Facts.Constants.RedRoot.LastEntries.Part000
public import Growth1324.Lower.Data.Facts.Constants.RedRoot.LastEntries.Part001
public import Growth1324.Lower.Data.Facts.Constants.RedRoot.LastEntries.Part002
public import Growth1324.Lower.Data.Facts.Constants.RedRoot.LastEntries.Part003
public import Growth1324.Lower.Data.Facts.Constants.RedRoot.LastEntries.Part004

/-! # The empty label and the whole table `last` at the red root

No kernel evaluation happens here. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det

theorem red_unit : unitOk 19 (rootFrame 19) redKit = true := Stage.red_unit

theorem red_last : lastOk 19 (rootFrame 19) redKit = true :=
  last_all Stage.red_dead (Stage.lastAt_of Stage.red_shapes Stage.red_last1)
    (Stage.lastAt_of Stage.red_shapes Stage.red_last2) (Stage.lastAt_of Stage.red_shapes Stage.red_last3)
    (Stage.lastAt_of Stage.red_shapes Stage.red_last4) (Stage.lastAt_of Stage.red_shapes Stage.red_last5)

end Domino.Motif.Eight.Arith.Pack
