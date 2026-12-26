import Tests.Upper.Rows.Dense.Samples

/-! Coarse row 4, rank 12, first half. Each refusal changes one thing in an accepted row.
For the room guard we also show the unguarded square test accepting the same
data. -/
namespace RowLeaf.Controls
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

theorem coarse_first : first (tiers true) rows 4 = true := by decide +kernel

/-! ### Norm: rank, room, sharpness, signs -/

/-- One row of the norm reads column 0 with weight `2^11`. The square is then above the
allowance. Rank 12 refuses. Rank 14 looks at another digit of the same square and accepts. -/
def loudC (m : Nat) : Tier :=
  { tiers true with m := m, H := spread 12 fun c => if c = 0 then two 11 else 0 }
theorem coarse_rank : (normOf (loudC 12) rows 4, normOf (loudC 14) rows 4) = (false,true) := by
  decide +kernel

/-- Without room the square test decides nothing. It accepts here, and the guard refuses. -/
def tightC : Tier := { tiers true with h := 2^55 }
theorem coarse_room : (normOf tightC rows 4,
    ballAt 110 12 (bowl tightC (rows.x 4)) (allow tightC (rows.x 4) (rows.g 4))) =
      (false,true) := by decide +kernel

theorem coarse_sharp : normOf (tiers true) { rows with g := fun _ => 1589 } 4 = false := by
  decide +kernel
theorem coarse_sign : normOf (tiers true) { rows with g := fun _ => -1590 } 4 = false := by
  decide +kernel
/-- The last extra input is `-1`. No read uses it. -/
theorem coarse_negative : first (tiers true) { rows with b := fun _ => enc 56 48 debit } 4 =
    false := by decide +kernel

/-- The predecessor of column 13 is column 3, ten columns back. Column 3 has none. -/
theorem coarse_slope : (slopeAt (tiers true) (rows.x 4) 3, slopeAt (tiers true) (rows.x 4) 13) =
    (input true 3, 2 * (input true 13 - input true 3)) := by decide +kernel

/-! ### Ranges, padding and presence -/

theorem coarse_range : first { tiers true with cx := fun _ => 2^40-1 } rows 4 = false := by
  decide +kernel
theorem coarse_reads_range : first { tiers true with cv := 2^40-1 } rows 4 = false := by
  decide +kernel

theorem coarse_no_label : first (tiers true) { rows with tag := fun _ => 0 } 4 = false := by
  decide +kernel
theorem coarse_no_copy : first (tiers true) { rows with copy := fun _ => 0 } 4 = false := by
  decide +kernel
theorem coarse_no_output : first (tiers true) { rows with out := fun _ => 0 } 4 = false := by
  decide +kernel

/-- A coarse reader takes the copy of a fine output, not the output, and the copy of a label. -/
theorem coarse_wrong_copy : first (tiers true) { rows with copy := rows.out } 4 = false := by
  decide +kernel
theorem coarse_wrong_label : first (tiers true) { rows with tag := rows.label } 4 = false := by
  decide +kernel

/-- Read 0 given the code of the unit instead of label 1. -/
theorem coarse_wrong_code : first (tiers true) { rows with row := fun _ => graph+1 } 4 =
    false := by decide +kernel
end
end RowLeaf.Controls
