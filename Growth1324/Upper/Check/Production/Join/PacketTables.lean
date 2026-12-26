import Growth1324.Upper.Check.Contours.Production.StateSide
import Growth1324.Upper.Check.Contours.Production.Windows.FoldBanks
import Growth1324.Upper.Data.Sites.Coarse.Plan.AllConstants
import Growth1324.Upper.Check.SiteWalk.Cells.TierRows
import Growth1324.Upper.Data.Records
import Growth1324.Upper.Data.Payments.Columns.Gap
import Growth1324.Upper.Data.Payments.Columns.AllColumns
import Growth1324.Upper.Data.Payments.Tags.Table
import Growth1324.Upper.Data.Payments.NormBounds.Table
import Growth1324.Upper.Data.Keys.Bare.Table
import Growth1324.Upper.Data.Keys.Octets.Table

/-! The tables of the one real packet. This module holds the data and no check.

`Y` names every table once, each from the module that owns its bytes. Nothing in it is an argument
and no field is a default. -/

namespace RealTables
open PacketJoin (dims real)

/-- The ten trees of the record files. -/
noncomputable abbrev T : PacketJoin.Trees := Growth1324.Upper.Data.Decode.recordTrees

/-- One tier. `true` is the coarse tier. The weights are a tree over the packed bank. -/
noncomputable def tier (t : Bool) : PacketJoin.TierTables where
  close := cond t _root_.Tables.coarseClose _root_.Tables.fineClose
  direct := PacketFields.directBank t
  up := cond t _root_.Tables.coarseUp _root_.Tables.fineUp
  fold := cond t FoldTables.coarseFold FoldTables.fineFold
  kit := cond t _root_.Tables.coarseKit _root_.Tables.fineKit
  offsets := cond t FoldTables.coarseOffsets WalkTables.fineOffsets
  mask := cond t FoldTables.coarseMask WalkTables.fineMask
  blank := cond t FoldTables.coarseBlank WalkTables.fineBlank
  root := cond t FoldTables.coarseRoot WalkTables.fineRoot
  weights := PayTab.Tab.fill (PacketFields.weightBank t).int
    (Nat.log2 ((dims t).m*(8*(dims t).k))+1) 0

/-- **Every table of the packet.** The state tables, the price, the tree and the constants of the
directory are those of `RealPacket.fill`. -/
noncomputable def Y : PacketJoin.Tables where
  files := T.files
  φ := _root_.Tables.phi
  tier := tier
  walks := GapReal.walkT
  stateRank := RealPacket.rankTab
  stateWord := RealPacket.wordTab
  stateNode := RealPacket.nodeTab
  stateCount := RealWalk.N
  cc := 256
  cap := 256
  ns := List.replicate 92 256 ++ [162]
  tree := RealWalk.realTree
  price := RealPacket.priceTab
  tags := J7.tags
  freeGauge := J7.freeGauge
  one := J7.one
  oct := J7.oct
  owner := T.owners
  columns := PayOrig.columns

/-! ### Where the records and the key words stand -/

theorem files_eq : Y.files = T.files := rfl
theorem real_files : (real Y).files = T.files := rfl
theorem owner_eq : Y.owner = T.owners := rfl
theorem edge_tree : T.edge = Growth1324.Upper.Data.Decode.Edges.tree := rfl
theorem owner_tree : T.owner = Growth1324.Upper.Data.Decode.Owners.tree := rfl
theorem one_eq : Y.one = J7.one := rfl
theorem oct_eq : Y.oct = J7.oct := rfl

theorem tier_real (t : Bool) : (real Y).tier t = tier t := by
  cases t <;> rfl

end RealTables
