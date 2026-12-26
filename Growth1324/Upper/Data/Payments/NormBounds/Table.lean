import Growth1324.Upper.Check.Walks.TableTree
import Growth1324.Upper.Data.Payments.NormBounds.Part000
import Growth1324.Upper.Data.Payments.NormBounds.Part001
import Growth1324.Upper.Data.Payments.NormBounds.Part002
import Growth1324.Upper.Data.Payments.NormBounds.Part003
import Growth1324.Upper.Data.Payments.NormBounds.Part004
import Growth1324.Upper.Data.Payments.NormBounds.Part005

/-! Free gauge of each code. Height 15, 23714 addresses. -/
set_option autoImplicit false
namespace J7
open PayTab.Tab (leaf node)

noncomputable def freeGauge : PayTab.Tab Int :=
(node (node (node FreeGauge.P0H12
FreeGauge.P1H12)
(node FreeGauge.P2H12
FreeGauge.P3H12))
(node (node FreeGauge.P4H12
FreeGauge.P5H12)
(leaf (Int.ofNat (nat_lit 0)))))

end J7
