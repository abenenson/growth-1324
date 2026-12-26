import Tests.Upper.Payments.Sixteen.Codes

/-! The receipts of eight label words. A receipt combines the 26 thin columns once. -/
namespace PayOrig

/-- The stored word and size of label `l` are the combination of the thin columns at its row. -/
abbrev Word (l : ℕ) : Prop := receipt columns lab book l = true

#count_heartbeats in
theorem word_1 : Word 1 := by decide +kernel
#count_heartbeats in
theorem word_2 : Word 2 := by decide +kernel
#count_heartbeats in
theorem word_3 : Word 3 := by decide +kernel
#count_heartbeats in
theorem word_4 : Word 4 := by decide +kernel
#count_heartbeats in
theorem word_5 : Word 5 := by decide +kernel
#count_heartbeats in
theorem word_6 : Word 6 := by decide +kernel
#count_heartbeats in
theorem word_7 : Word 7 := by decide +kernel
#count_heartbeats in
theorem word_8 : Word 8 := by decide +kernel

end PayOrig
