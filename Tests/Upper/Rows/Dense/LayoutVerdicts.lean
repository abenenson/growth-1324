import Tests.Upper.Rows.Dense.Verdicts
import Tests.Upper.Rows.Dense.LayoutRows

/-! The verdicts of `Tests.Upper.Rows.Dense.LayoutRows` on the production definitions, at the
scalars of the certificate layout. Nothing is evaluated here. -/
namespace RowLeaf.Controls

noncomputable section

theorem layout_batch_coarse : BatchZ.batchWord (reads (scaled_ready tables) rowsL) (store rowsL)
    true [four] = true := by
  refine (packet_batch (scaled_ready tables) layout_width four (by decide)).trans ?_
  change (first (scaled tables true) rowsL 4 && signed (layoutSize true) coarseL) = true
  rw [layout_coarse_first,(leaf_signed layout_coarse_leaf).1]
  rfl

theorem layout_batch_fine : BatchZ.batchWord (reads (scaled_ready tables) rowsL) (store rowsL)
    false [five] = true := by
  refine (packet_batch (scaled_ready tables) layout_width five (by decide)).trans ?_
  change (first (scaled tables false) rowsL 5 && signed (layoutSize false) fineL) = true
  rw [layout_fine_first,(leaf_signed layout_fine_leaf).1]
  rfl

/-- Without its copies the coarse row is refused by production at these scalars too. -/
theorem layout_batch_no_copy : BatchZ.batchWord
    (reads (scaled_ready tables) { rowsL with copy := fun _ => 0 })
    (store { rowsL with copy := fun _ => 0 }) true [four] = false :=
  refused (R := { rowsL with copy := fun _ => 0 }) (scaled_ready tables) layout_width four
    (show 255 < 256 by decide) layout_coarse_no_copy

#print axioms layout_batch_coarse
#print axioms layout_batch_fine
#print axioms layout_batch_no_copy
end
end RowLeaf.Controls
