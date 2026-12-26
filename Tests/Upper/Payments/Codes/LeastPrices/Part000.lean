import Growth1324.Upper.Check.Payments.Codes.SharedReads

/-! Some codes and the codes next to them on the shared tables: accepted at the least price,
    refused
one below. Part 1 of 4. -/
namespace PayCodes.Least0
open PayFold (chunk lists)
open PayOrig (columns priced)

theorem least_1481 : chunk lists columns graph (priced book 36645908443) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node .nil 4 .nil)) 5 (.node (.node (.node .nil 579 .nil) 825
    .nil) 884 (.node .nil 889 .nil))) 1481 1 = true := by
  decide +kernel
theorem below_1481 : chunk lists columns graph (priced book 36645908442) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node .nil 4 .nil)) 5 (.node (.node (.node .nil 579 .nil) 825
    .nil) 884 (.node .nil 889 .nil))) 1481 1 = false := by
  decide +kernel
theorem least_1482 : chunk lists columns graph (priced book 26681649995) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node .nil 4 .nil)) 5 (.node (.node (.node .nil 579 .nil) 825
    .nil) 884 (.node .nil 885 .nil))) 1482 1 = true := by
  decide +kernel
theorem below_1482 : chunk lists columns graph (priced book 26681649994) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node .nil 4 .nil)) 5 (.node (.node (.node .nil 579 .nil) 825
    .nil) 884 (.node .nil 885 .nil))) 1482 1 = false := by
  decide +kernel
theorem least_1483 : chunk lists columns graph (priced book 33531218427) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node .nil 4 .nil)) 5 (.node (.node (.node .nil 6 .nil) 449
    .nil) 508 (.node .nil 513 .nil))) 1483 1 = true := by
  decide +kernel
theorem below_1483 : chunk lists columns graph (priced book 33531218426) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node .nil 4 .nil)) 5 (.node (.node (.node .nil 6 .nil) 449
    .nil) 508 (.node .nil 513 .nil))) 1483 1 = false := by
  decide +kernel
theorem least_3485 : chunk lists columns graph (priced book 9465508177) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 4864 (.node (.node .nil 4865 .nil) 4866 .nil)) 4867 (.node (.node
    (.node .nil 4868 .nil) 4869 .nil) 4870 (.node .nil 4871 .nil))) 3485 1 = true := by
  decide +kernel
theorem below_3485 : chunk lists columns graph (priced book 9465508176) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 4864 (.node (.node .nil 4865 .nil) 4866 .nil)) 4867 (.node (.node
    (.node .nil 4868 .nil) 4869 .nil) 4870 (.node .nil 4871 .nil))) 3485 1 = false := by
  decide +kernel
theorem least_3486 : chunk lists columns graph (priced book 57009989697) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 4239 .nil) 4668 .nil)) 4800 (.node (.node
    (.node .nil 4842 .nil) 4856 .nil) 4861 (.node .nil 4863 .nil))) 3486 1 = true := by
  decide +kernel
theorem below_3486 : chunk lists columns graph (priced book 57009989696) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 4239 .nil) 4668 .nil)) 4800 (.node (.node
    (.node .nil 4842 .nil) 4856 .nil) 4861 (.node .nil 4863 .nil))) 3486 1 = false := by
  decide +kernel
theorem least_3487 : chunk lists columns graph (priced book 39360773573) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 4239 .nil) 4668 .nil)) 4800 (.node (.node
    (.node .nil 4842 .nil) 4856 .nil) 4861 (.node .nil 4862 .nil))) 3487 1 = true := by
  decide +kernel
theorem below_3487 : chunk lists columns graph (priced book 39360773572) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 4239 .nil) 4668 .nil)) 4800 (.node (.node
    (.node .nil 4842 .nil) 4856 .nil) 4861 (.node .nil 4862 .nil))) 3487 1 = false := by
  decide +kernel
theorem least_4445 : chunk lists columns graph (priced book 31899159447) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 2810 .nil) 2811 .nil)) 2812 (.node (.node
    (.node .nil 3166 .nil) 3180 .nil) 3185 (.node .nil 3187 .nil))) 4445 1 = true := by
  decide +kernel
theorem below_4445 : chunk lists columns graph (priced book 31899159446) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 2810 .nil) 2811 .nil)) 2812 (.node (.node
    (.node .nil 3166 .nil) 3180 .nil) 3185 (.node .nil 3187 .nil))) 4445 1 = false := by
  decide +kernel
theorem least_4446 : chunk lists columns graph (priced book 22752266646) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 2810 .nil) 2811 .nil)) 2812 (.node (.node
    (.node .nil 3166 .nil) 3180 .nil) 3185 (.node .nil 3186 .nil))) 4446 1 = true := by
  decide +kernel
theorem below_4446 : chunk lists columns graph (priced book 22752266645) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 2810 .nil) 2811 .nil)) 2812 (.node (.node
    (.node .nil 3166 .nil) 3180 .nil) 3185 (.node .nil 3186 .nil))) 4446 1 = false := by
  decide +kernel
theorem least_4447 : chunk lists columns graph (priced book 23252272196) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 2810 .nil) 2811 .nil)) 2812 (.node (.node
    (.node .nil 3166 .nil) 3180 .nil) 3181 (.node .nil 3184 .nil))) 4447 1 = true := by
  decide +kernel
theorem below_4447 : chunk lists columns graph (priced book 23252272195) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 2810 .nil) 2811 .nil)) 2812 (.node (.node
    (.node .nil 3166 .nil) 3180 .nil) 3181 (.node .nil 3184 .nil))) 4447 1 = false := by
  decide +kernel
theorem least_7409 : chunk lists columns graph (priced book 26580032652) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 4864 (.node (.node .nil 6294 .nil) 6295 .nil)) 6659 (.node (.node
    (.node .nil 6660 .nil) 6661 .nil) 6677 (.node .nil 6679 .nil))) 7409 1 = true := by
  decide +kernel
theorem below_7409 : chunk lists columns graph (priced book 26580032651) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 4864 (.node (.node .nil 6294 .nil) 6295 .nil)) 6659 (.node (.node
    (.node .nil 6660 .nil) 6661 .nil) 6677 (.node .nil 6679 .nil))) 7409 1 = false := by
  decide +kernel
theorem least_7410 : chunk lists columns graph (priced book 16316403291) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 4864 (.node (.node .nil 6294 .nil) 6295 .nil)) 6659 (.node (.node
    (.node .nil 6660 .nil) 6661 .nil) 6677 (.node .nil 6678 .nil))) 7410 1 = true := by
  decide +kernel
theorem below_7410 : chunk lists columns graph (priced book 16316403290) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 4864 (.node (.node .nil 6294 .nil) 6295 .nil)) 6659 (.node (.node
    (.node .nil 6660 .nil) 6661 .nil) 6677 (.node .nil 6678 .nil))) 7410 1 = false := by
  decide +kernel
theorem least_7411 : chunk lists columns graph (priced book 31269286962) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 4864 (.node (.node .nil 6294 .nil) 6295 .nil)) 6659 (.node (.node
    (.node .nil 6660 .nil) 6661 .nil) 6677 (.node .nil 6678 .nil))) 7411 1 = true := by
  decide +kernel
theorem below_7411 : chunk lists columns graph (priced book 31269286961) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 4864 (.node (.node .nil 6294 .nil) 6295 .nil)) 6659 (.node (.node
    (.node .nil 6660 .nil) 6661 .nil) 6677 (.node .nil 6678 .nil))) 7411 1 = false := by
  decide +kernel

end PayCodes.Least0
