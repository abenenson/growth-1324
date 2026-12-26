import Tests.Upper.Payments.Sixteen.Codes

/-! Controls for the original test, apart from the price: adjacent 480-bit step outcomes, a size
past its guard, wrong or missing entries, and wrong label words. -/
namespace PayOrig
open PayTab PayCheck FreeRound
open PayPack hiding Columns

/-- The stored vector of a code, found through its block. -/
noncomputable def vecOf (w : Graph.Word) : Vec := match PayShard.direct tables w with
  | some a => PayShard.vector book a
  | none => fun _ => 0

/-- The 480-bit step of code 18842 with its gauge lowered by `cut`. -/
noncomputable def stepAt (cut : ℤ) : Bool :=
  let v := vecOf (PayShard.code c18842)
  PayPack.test 479 columns.wide (stepCell (stored columns lab) v (transform free v (6585001529 - cut)))

/-- The step passes at cut 5842391417 and fails at cut 5842391418. -/
theorem step_least : stepAt 5842391417 = true := by decide +kernel
theorem step_below : stepAt 5842391418 = false := by decide +kernel

/-- Code 23709 fails with the stored word values and every psi size set to `2^479`. -/
theorem past_guard : run { columns with psi := fun j => ((columns.psi j).1,2^479) } lab tables book
    (PayShard.code c23709) = false := by decide +kernel

/-- A code outside the literal tables. -/
theorem absent : run columns lab tables book (PayShard.code ⟨100,by decide⟩) = false := by
  decide +kernel
theorem no_block : run columns lab ⟨fun _ => none,fun _ => none⟩ book
    (PayShard.code c18850) = false := by decide +kernel
/-- Code 18850 fails when every block lookup returns 73785. -/
theorem other_block : run columns lab ⟨fun _ => some 73785,fun _ => none⟩ book
    (PayShard.code c18850) = false := by decide +kernel
theorem dropped_tag : run columns lab tables { book with tags := fun _ => [1,2,3,4,5,6,7,8,9] }
    (PayShard.code c18850) = false := by decide +kernel

/-- The run does read the stored label words. -/
theorem zero_words : run columns (fun _ => (0,0)) tables book (PayShard.code c3486) = false := by
  decide +kernel
/-- A receipt refuses a word off by one and a size off by one. -/
theorem word_off : receipt columns (fun l => ((lab l).1+1,(lab l).2)) book 8 = false := by
  decide +kernel
theorem size_off : receipt columns (fun l => ((lab l).1,(lab l).2-1)) book 8 = false := by
  decide +kernel

end PayOrig
