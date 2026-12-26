import Growth1324.Upper.Check.Payments.Sites.StoredBanks

/-! The presence test on all five windows. -/
namespace PaySites
theorem here0 : sweep (upto 16796 (hereOK bank)) 12 (4096*0) = true := by decide +kernel
theorem here1 : sweep (upto 16796 (hereOK bank)) 12 (4096*1) = true := by decide +kernel
theorem here2 : sweep (upto 16796 (hereOK bank)) 12 (4096*2) = true := by decide +kernel
theorem here3 : sweep (upto 16796 (hereOK bank)) 12 (4096*3) = true := by decide +kernel
theorem here4 : sweep (upto 16796 (hereOK bank)) 12 (4096*4) = true := by decide +kernel
end PaySites
