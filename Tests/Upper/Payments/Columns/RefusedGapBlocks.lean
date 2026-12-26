import Tests.Support.Upper.GapColumn
import Tests.Upper.Payments.Columns.RefusedGapRows

/-! Changed inputs of the block of 256 states: the first and the last state, in the stored rows and
in the column word, and a wrong walk inside a block of rows. -/
set_option Elab.async false
namespace GapReal
open GapRow PayPack PayBlocks

/-- Raise entry `j` of the stored row of state `i` by one. -/
def dent (G : ℕ → List ℕ) (i j : ℕ) : ℕ → List ℕ :=
  fun k => if k = i then change (G k) j (· + 1) else G k

/-- Change the lowest bit of field `i` of a word. -/
def flip (w : ℤ) (i : ℕ) : ℤ := Int.ofNat (Nat.xor w.toNat (Nat.pow 2 (480*i)))

theorem dent_first : part 480 gapOffset (gap (dent first 0 1) 1) (column 1).1 0 256
    (Int.ofNat peak01) = false := by decide +kernel
theorem dent_last : part 480 gapOffset (gap (dent first 255 1) 1) (column 1).1 0 256
    (Int.ofNat peak01) = false := by decide +kernel

theorem bit_first : part 480 gapOffset (gap first 1) (flip (column 1).1 0) 0 256
    (Int.ofNat peak01) = false := by decide +kernel
theorem bit_last : part 480 gapOffset (gap first 1) (flip (column 1).1 255) 0 256
    (Int.ofNat peak01) = false := by decide +kernel

-- The independent row check also refuses each of the two changed rows.
theorem dent_row_first : rowsOK row path (dent first 0 1) 0 1 = false := by decide +kernel
theorem dent_row_last : rowsOK row path (dent first 255 1) 255 1 = false := by decide +kernel

-- State 7 with the walk of state 8, and a block that runs past the last state.
theorem walk_inside : rowsOK row (fun i => if i.val = 7 then path 8 else path i) first 6 3 =
    false := by decide +kernel
theorem past_end : rowsOK row path first 16796 1 = false := by decide +kernel

end GapReal
