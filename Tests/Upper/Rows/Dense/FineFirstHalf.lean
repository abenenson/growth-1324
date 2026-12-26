import Tests.Upper.Rows.Dense.Samples

/-! Fine row 5, rank 14, first half. Each refusal changes one thing in an accepted row.
The room control compares the guarded norm with the unguarded ball test on the same
data. -/
namespace RowLeaf.Controls
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

theorem fine_first : first (tiers false) rows 5 = true := by decide +kernel

/-! ### Norm -/

/-- One row of the norm, the last, reads column 13. Rank 14 refuses and rank 12 accepts. -/
def loudF (m : Nat) : Tier :=
  { tiers false with m := m, H := spread 14 fun c => if c = 13 then two 15 else 0 }
theorem fine_rank : (normOf (loudF 14) rows 5, normOf (loudF 12) rows 5) = (false,true) := by
  decide +kernel

def tightF : Tier := { tiers false with h := 2^55 }
theorem fine_room : (normOf tightF rows 5,
    ballAt 110 14 (bowl tightF (rows.x 5)) (allow tightF (rows.x 5) (rows.g 5))) =
      (false,true) := by decide +kernel

theorem fine_sharp : normOf (tiers false) { rows with g := fun _ => 1772 } 5 = false := by
  decide +kernel
theorem fine_sign : normOf (tiers false) { rows with g := fun _ => -1773 } 5 = false := by
  decide +kernel
theorem fine_negative : first (tiers false) { rows with b := fun _ => enc 56 48 debit } 5 =
    false := by decide +kernel

/-- The predecessor of column 23 is column 3, twenty columns back. Column 13 has none. -/
theorem fine_slope : (slopeAt (tiers false) (rows.x 5) 13,
    slopeAt (tiers false) (rows.x 5) 23) =
      (2 * input false 13, 3 * (input false 23 - input false 3)) := by decide +kernel

/-! ### Ranges, padding and presence -/

theorem fine_range : first { tiers false with cx := fun _ => 2^40-1 } rows 5 = false := by
  decide +kernel
theorem fine_reads_range : first { tiers false with cv := 2^40-1 } rows 5 = false := by
  decide +kernel

theorem fine_no_label : first (tiers false) { rows with label := fun _ => 0 } 5 = false := by
  decide +kernel
theorem fine_no_output : first (tiers false) { rows with out := fun _ => 0 } 5 = false := by
  decide +kernel
/-- A fine reader never asks for a copy. -/
theorem fine_no_copy : first (tiers false)
    { rows with copy := fun _ => 0, tag := fun _ => 0 } 5 = true := by decide +kernel
theorem fine_wrong_label : first (tiers false) { rows with label := rows.tag } 5 = false := by
  decide +kernel
theorem fine_wrong_code : first (tiers false) { rows with row := fun _ => graph+1 } 5 =
    false := by decide +kernel

/-- Read 3 with its own vector. At width 20 it passes, at width 10 fields 10 to 19 must be zero. -/
theorem padding : (readAt (tiers false) (rows.x 5) (rows.b 5) 3 20 (read 20 3),
    readAt (tiers false) (rows.x 5) (rows.b 5) 3 10 (read 20 3)) = (true,false) := by
  decide +kernel
end
end RowLeaf.Controls
