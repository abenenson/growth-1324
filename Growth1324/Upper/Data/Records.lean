import Growth1324.Upper.Check.Production.Premises.Evidence
import Growth1324.Upper.Data.Rows.Blocks.Table
import Growth1324.Upper.Data.Rows.Gauges.Table
import Growth1324.Upper.Data.Rows.OutputStarts.Table
import Growth1324.Upper.Data.Rows.Outputs.Table
import Growth1324.Upper.Data.Copies.Starts.Table
import Growth1324.Upper.Data.Copies.Records.Table
import Growth1324.Upper.Data.Labels.Values.Table
import Growth1324.Upper.Data.Labels.Copies.Table
import Growth1324.Upper.Data.Rows.Owners.Table

/-! The record trees in the order used by the packet. A zero chunk has a leaf of its own. -/

namespace Growth1324.Upper.Data.Decode

/-- The nine record trees and the coefficient tree used by the packet. -/
noncomputable def recordTrees : PacketJoin.Trees where
  edge := Edges.tree
  gauge := Gauges.tree
  start := OutputStarts.tree
  out := Outputs.tree
  cstart := CopyStarts.tree
  copy := Copies.tree
  label := Labels.tree
  labc := LabelFlags.tree
  owner := Owners.tree
  maps := PacketJoin.mapsTree

example : recordTrees.files.maps = PacketJoin.mapsFile := rfl

end Growth1324.Upper.Data.Decode
