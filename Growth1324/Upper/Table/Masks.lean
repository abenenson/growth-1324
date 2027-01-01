module

public import Growth1324.Upper.Table.Given

@[expose] public section

/-! # The masks

The command computes the masks and shifts that move the fields of a long number. They depend only
on the list of the forests, and `prices` also on the prices of the table. **The proof does not
rely on this computation.** A wrong mask makes a check fail, or a later theorem that says where a
network moves the fields. This module states no theorem. -/

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Growth1324.Upper.Table

packed_masks

end Growth1324.Upper.Table
