import Growth1324.Upper.Check.Payments.Codes.SharedReads

/-! Some codes and the codes next to them on the shared tables: accepted at the least price,
    refused
one below. Part 3 of 4. -/
namespace PayCodes.Least2
open PayFold (chunk lists)
open PayOrig (columns priced)

theorem least_18841 : chunk lists columns graph (priced book 8576645741) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 4 .nil) 5 .nil)) 6 (.node (.node (.node .nil
    7 .nil) 61 .nil) 62 (.node .nil 64 .nil))) 18841 1 = true := by
  decide +kernel
theorem below_18841 : chunk lists columns graph (priced book 8576645740) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 4 .nil) 5 .nil)) 6 (.node (.node (.node .nil
    7 .nil) 61 .nil) 62 (.node .nil 64 .nil))) 18841 1 = false := by
  decide +kernel
theorem least_18842 : chunk lists columns graph (priced book 7970113730) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 4 .nil) 5 .nil)) 6 (.node (.node (.node .nil
    7 .nil) 61 .nil) 62 (.node .nil 63 .nil))) 18842 1 = true := by
  decide +kernel
theorem below_18842 : chunk lists columns graph (priced book 7970113729) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 4 .nil) 5 .nil)) 6 (.node (.node (.node .nil
    7 .nil) 61 .nil) 62 (.node .nil 63 .nil))) 18842 1 = false := by
  decide +kernel
theorem least_18843 : chunk lists columns graph (priced book 10324921922) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 4 .nil) 5 .nil)) 6 (.node (.node (.node .nil
    7 .nil) 8 .nil) 28 (.node .nil 30 .nil))) 18843 1 = true := by
  decide +kernel
theorem below_18843 : chunk lists columns graph (priced book 10324921921) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 4 .nil) 5 .nil)) 6 (.node (.node (.node .nil
    7 .nil) 8 .nil) 28 (.node .nil 30 .nil))) 18843 1 = false := by
  decide +kernel
theorem least_18849 : chunk lists columns graph (priced book 8471740275) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 4 .nil) 5 .nil)) 6 (.node (.node (.node .nil
    7 .nil) 8 .nil) 9 (.node .nil 12 .nil))) 18849 1 = true := by
  decide +kernel
theorem below_18849 : chunk lists columns graph (priced book 8471740274) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 4 .nil) 5 .nil)) 6 (.node (.node (.node .nil
    7 .nil) 8 .nil) 9 (.node .nil 12 .nil))) 18849 1 = false := by
  decide +kernel
theorem least_18850 : chunk lists columns graph (priced book 7939391272) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 4 .nil) 5 .nil)) 6 (.node (.node (.node .nil
    7 .nil) 8 .nil) 9 (.node .nil 11 .nil))) 18850 1 = true := by
  decide +kernel
theorem below_18850 : chunk lists columns graph (priced book 7939391271) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 4 .nil) 5 .nil)) 6 (.node (.node (.node .nil
    7 .nil) 8 .nil) 9 (.node .nil 11 .nil))) 18850 1 = false := by
  decide +kernel
theorem least_18851 : chunk lists columns graph (priced book 7391951006) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 4 .nil) 5 .nil)) 6 (.node (.node (.node .nil
    7 .nil) 8 .nil) 9 (.node .nil 10 .nil))) 18851 1 = true := by
  decide +kernel
theorem below_18851 : chunk lists columns graph (priced book 7391951005) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 4 .nil) 5 .nil)) 6 (.node (.node (.node .nil
    7 .nil) 8 .nil) 9 (.node .nil 10 .nil))) 18851 1 = false := by
  decide +kernel
theorem least_18852 : chunk lists columns graph (priced book 623052884866) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 2810 .nil) 3615 .nil)) 3848 (.node (.node
    (.node .nil 3916 .nil) 3936 .nil) 3942 (.node .nil 3944 .nil))) 18852 1 = true := by
  decide +kernel
theorem below_18852 : chunk lists columns graph (priced book 623052884865) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 2810 .nil) 3615 .nil)) 3848 (.node (.node
    (.node .nil 3916 .nil) 3936 .nil) 3942 (.node .nil 3944 .nil))) 18852 1 = false := by
  decide +kernel
theorem least_19266 : chunk lists columns graph (priced book 632350331072) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 2810 .nil) 3615 .nil)) 3616 (.node (.node
    (.node .nil 3617 .nil) 3618 .nil) 3619 (.node .nil 3620 .nil))) 19266 1 = true := by
  decide +kernel
theorem below_19266 : chunk lists columns graph (priced book 632350331071) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 2810 .nil) 3615 .nil)) 3616 (.node (.node
    (.node .nil 3617 .nil) 3618 .nil) 3619 (.node .nil 3620 .nil))) 19266 1 = false := by
  decide +kernel
theorem least_19267 : chunk lists columns graph (priced book 632378240799) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 2810 .nil) 3615 .nil)) 3616 (.node (.node
    (.node .nil 3617 .nil) 3618 .nil) 3627 (.node .nil 3629 .nil))) 19267 1 = true := by
  decide +kernel
theorem below_19267 : chunk lists columns graph (priced book 632378240798) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 2810 .nil) 3615 .nil)) 3616 (.node (.node
    (.node .nil 3617 .nil) 3618 .nil) 3627 (.node .nil 3629 .nil))) 19267 1 = false := by
  decide +kernel
theorem least_19268 : chunk lists columns graph (priced book 632270096086) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 2810 .nil) 3615 .nil)) 3616 (.node (.node
    (.node .nil 3617 .nil) 3618 .nil) 3627 (.node .nil 3629 .nil))) 19268 1 = true := by
  decide +kernel
theorem below_19268 : chunk lists columns graph (priced book 632270096085) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 2810 .nil) 3615 .nil)) 3616 (.node (.node
    (.node .nil 3617 .nil) 3618 .nil) 3627 (.node .nil 3629 .nil))) 19268 1 = false := by
  decide +kernel
theorem least_22230 : chunk lists columns graph (priced book 633737490206) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 4 .nil) 5 .nil)) 6 (.node (.node (.node .nil
    204 .nil) 205 .nil) 223 (.node .nil 226 .nil))) 22230 1 = true := by
  decide +kernel
theorem below_22230 : chunk lists columns graph (priced book 633737490205) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 4 .nil) 5 .nil)) 6 (.node (.node (.node .nil
    204 .nil) 205 .nil) 223 (.node .nil 226 .nil))) 22230 1 = false := by
  decide +kernel
theorem least_22231 : chunk lists columns graph (priced book 633475944739) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 4 .nil) 5 .nil)) 6 (.node (.node (.node .nil
    204 .nil) 205 .nil) 215 (.node .nil 219 .nil))) 22231 1 = true := by
  decide +kernel
theorem below_22231 : chunk lists columns graph (priced book 633475944738) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 4 .nil) 5 .nil)) 6 (.node (.node (.node .nil
    204 .nil) 205 .nil) 215 (.node .nil 219 .nil))) 22231 1 = false := by
  decide +kernel

end PayCodes.Least2
