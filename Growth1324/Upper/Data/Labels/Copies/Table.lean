import Growth1324.Upper.Check.Production.CoefficientFile
import Growth1324.Upper.Data.Labels.Copies.Part000

/-! Whether a label has a copy, 32 bits each. No label has one, so every chunk is zero. The file has 6919
records of 4 bytes in 4 chunks of 2048. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.Decode.LabelFlags
open PayTab (Tab)

/-- The chunks in a tree of height 2. -/
noncomputable def tree : Tab ℕ :=
  .node (.node (.leaf chunk00000) (.leaf chunk00001)) (.node (.leaf chunk00002) (.leaf chunk00003))

/-- The indexed records in their original order. -/
noncomputable def file : Decode.File := PacketJoin.fileOf 6919 2048 2 tree

end Growth1324.Upper.Data.Decode.LabelFlags
