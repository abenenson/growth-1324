import Growth1324.Upper.Check.Payments.Columns.ColumnReceipts

/-! The last conjunct of `PaySite.pre`. It bounds the number of labels and reads no table, so it
holds for every packet. -/
namespace FeatureColumns
open PayShard

/-- There are exactly 6,917 labels that end in a close. -/
theorem count_value : cell (counts 18) 9 = 6917 := by decide +kernel

/-- **The count test of the columns.** The bound is exact. -/
theorem count_ok : PayPack.countOK = true := decide_eq_true (Nat.le_of_eq count_value)

/-- One label less is refused. -/
theorem count_tight : decide (cell (counts 18) 9 ≤ 6916) = false := by
  rw [count_value]
  decide

end FeatureColumns
