import Tests.Upper.Payments.Sixteen.Codes

/-! Refusals of the original test at sixteen prices, each one unit below an accepted price.
`Tests.Upper.Payments.Sixteen.LeastPrices` proves that each code passes at the next price. -/
namespace PayOrig

#count_heartbeats in
theorem below_3486 : Refuses c3486 57009989696 := by decide +kernel
#count_heartbeats in
theorem below_18842 : Refuses c18842 7970113729 := by decide +kernel
#count_heartbeats in
theorem below_23709 : Refuses c23709 632129688846 := by decide +kernel
#count_heartbeats in
theorem below_18850 : Refuses c18850 7939391271 := by decide +kernel
#count_heartbeats in
theorem below_22284 : Refuses c22284 637091536872 := by decide +kernel
#count_heartbeats in
theorem below_23701 : Refuses c23701 632237621571 := by decide +kernel
#count_heartbeats in
theorem below_17676 : Refuses c17676 10691557710 := by decide +kernel
#count_heartbeats in
theorem below_18851 : Refuses c18851 7391951005 := by decide +kernel
#count_heartbeats in
theorem below_1482 : Refuses c1482 26681649994 := by decide +kernel
#count_heartbeats in
theorem below_4446 : Refuses c4446 22752266645 := by decide +kernel
#count_heartbeats in
theorem below_7410 : Refuses c7410 16316403290 := by decide +kernel
#count_heartbeats in
theorem below_10374 : Refuses c10374 394349977175 := by decide +kernel
#count_heartbeats in
theorem below_13339 : Refuses c13339 117276862434 := by decide +kernel
#count_heartbeats in
theorem below_16303 : Refuses c16303 30198770595 := by decide +kernel
#count_heartbeats in
theorem below_19267 : Refuses c19267 632378240798 := by decide +kernel
#count_heartbeats in
theorem below_22231 : Refuses c22231 633475944738 := by decide +kernel

end PayOrig
