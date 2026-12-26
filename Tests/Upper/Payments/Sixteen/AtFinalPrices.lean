import Tests.Upper.Payments.Sixteen.Codes

/-! Sixteen codes through the original 480-bit test, at the final prices and full width. Each code
is its own theorem, so the kernel can drop its intermediate words before the next one. -/
namespace PayOrig

#count_heartbeats in
theorem ok_3486 : Pays c3486 := by decide +kernel
#count_heartbeats in
theorem ok_18842 : Pays c18842 := by decide +kernel
#count_heartbeats in
theorem ok_23709 : Pays c23709 := by decide +kernel
#count_heartbeats in
theorem ok_18850 : Pays c18850 := by decide +kernel
#count_heartbeats in
theorem ok_22284 : Pays c22284 := by decide +kernel
#count_heartbeats in
theorem ok_23701 : Pays c23701 := by decide +kernel
#count_heartbeats in
theorem ok_17676 : Pays c17676 := by decide +kernel
#count_heartbeats in
theorem ok_18851 : Pays c18851 := by decide +kernel
#count_heartbeats in
theorem ok_1482 : Pays c1482 := by decide +kernel
#count_heartbeats in
theorem ok_4446 : Pays c4446 := by decide +kernel
#count_heartbeats in
theorem ok_7410 : Pays c7410 := by decide +kernel
#count_heartbeats in
theorem ok_10374 : Pays c10374 := by decide +kernel
#count_heartbeats in
theorem ok_13339 : Pays c13339 := by decide +kernel
#count_heartbeats in
theorem ok_16303 : Pays c16303 := by decide +kernel
#count_heartbeats in
theorem ok_19267 : Pays c19267 := by decide +kernel
#count_heartbeats in
theorem ok_22231 : Pays c22231 := by decide +kernel

end PayOrig
