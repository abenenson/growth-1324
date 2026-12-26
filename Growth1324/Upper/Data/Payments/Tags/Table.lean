import Growth1324.Upper.Check.Walks.TableTree
import Growth1324.Upper.Data.Payments.Tags.Part000
import Growth1324.Upper.Data.Payments.Tags.Part001
import Growth1324.Upper.Data.Payments.Tags.Part002
import Growth1324.Upper.Data.Payments.Tags.Part003
import Growth1324.Upper.Data.Payments.Tags.Part004
import Growth1324.Upper.Data.Payments.Tags.Part005

/-! Prefix labels of each code. Height 15, 23714 addresses. -/
set_option autoImplicit false
namespace J7
open PayTab.Tab (leaf node)

noncomputable def tags : PayTab.Tab (List Nat) :=
(node (node (node Tags.P0H12
Tags.P1H12)
(node Tags.P2H12
Tags.P3H12))
(node (node Tags.P4H12
Tags.P5H12)
(leaf [])))

end J7
