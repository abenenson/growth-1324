import Growth1324.Upper.Check.Payments.Columns.Gap.PacketColumns

/-! The column test refuses a flipped bit, a cleared 480-bit field at site 7 of column 1 and a wrong
size, for every packet with the real features, columns and walks. -/
open Lean Elab Command in
run_cmd do
  if autoImplicit.get (← getOptions) then throwError "autoImplicit is on"

namespace GapColumns
open PayPack PacketJoin
noncomputable section

/-- Column 1 with the lowest bit of the entry of site 7 changed. -/
def bentCell : Cell :=
  (Int.ofNat (Nat.xor PayOrig.psi01 (Nat.pow 2 (Nat.mul 480 7))),(PayOrig.columns.psi 1).2)

/-- Column 1 without the entry of site 7. -/
def erasedCell : Cell :=
  (Int.ofNat (Nat.sub PayOrig.psi01 (Nat.mul (P9Leaf.field 480 PayOrig.psi01 7)
    (Nat.pow 2 (Nat.mul 480 7)))),(PayOrig.columns.psi 1).2)

/-- Column 1 with its size raised by one. -/
def largeCell : Cell := ((PayOrig.columns.psi 1).1,(PayOrig.columns.psi 1).2+1)

theorem bent_ne : decide (bentCell = PayOrig.columns.psi 1) = false := by decide +kernel
theorem erased_ne : decide (erasedCell = PayOrig.columns.psi 1) = false := by decide +kernel
theorem large_ne : decide (largeCell = PayOrig.columns.psi 1) = false := by decide +kernel

variable {X : PacketJoin.Tables} (hφ : X.φ = _root_.Tables.phi)
  (hc : X.columns = PayOrig.columns) (hw : X.walks = GapReal.walkT)
include hφ hc hw

theorem bent_refused : PayShift.column 480 gapOffset (PaySite.psi (input X) (cache X))
    (fun _ => bentCell) 1 = false :=
  only_cell hφ hc hw 1 _ (of_decide_eq_false bent_ne)

theorem erased_refused : PayShift.column 480 gapOffset (PaySite.psi (input X) (cache X))
    (fun _ => erasedCell) 1 = false :=
  only_cell hφ hc hw 1 _ (of_decide_eq_false erased_ne)

theorem large_refused : PayShift.column 480 gapOffset (PaySite.psi (input X) (cache X))
    (fun _ => largeCell) 1 = false :=
  only_cell hφ hc hw 1 _ (of_decide_eq_false large_ne)

end
end GapColumns
