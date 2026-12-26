import Growth1324.Upper.Check.Payments.Columns.Gap.GapPresence
import Growth1324.Upper.Data.Payments.Columns.Gap

/-! Missing records at site 9690: the own row, the row of one cell, the stored row, and the walk. -/
set_option Elab.async false
namespace GapReal
open GapRow PayWalk

-- The own row, the row of one cell, the stored row, and 26 stored zeros.
theorem no_own_row : rowOK (fun i => if i.val = 9690 then [] else row i) 9690 (path 9690)
    (gapAt 9) = false := by decide +kernel
theorem no_cell_row : rowOK (fun i => if i.val = 4863 then [] else row i) 9690 (path 9690)
    (gapAt 9) = false := by decide +kernel
theorem no_stored_row : rowOK row 9690 (path 9690) [] = false := by decide +kernel
theorem zero_stored_row : rowOK row 9690 (path 9690) (List.replicate 26 0) = false := by
  decide +kernel

/-- The default of a missing walk in `PayTab.walkAt`. -/
def noWalk (i : Fin 16796) : Walk 16796 := ⟨i,Vector.replicate 11 (i,0)⟩

/-- The default walk stays at its own site, so its row is `A*Q^10` times the feature. That row
passes. The original stored row fails with this walk, and `walkHere` detects absence. -/
theorem no_walk_passes : rowOK row 9690 (noWalk 9690) ((row 9690).map fun f =>
    Nat.sub (Nat.add (Nat.mul (Nat.mul 424128020 (Nat.pow 2 300)) f) (Nat.pow 2 374))
      (Nat.mul (Nat.mul 424128020 (Nat.pow 2 300)) (Nat.pow 2 42))) = true := by
  decide +kernel
theorem no_walk_refused : rowOK row 9690 (noWalk 9690) (gapAt 9) = false := by decide +kernel
theorem no_walk_here : walkHere (.leaf (noWalk 9690)) 15 9690 = false := by decide +kernel
theorem other_key : walkHere (.leaf (noWalk 9691)) 0 (0 : Fin 16796) = false := by
  decide +kernel

end GapReal
