module

public import Growth1324.Lower.Finite.Sites.Walks.RealStore
public import Growth1324.Lower.Data.Sites.Labels.Table

/-! # Walks below the cuts 492 to 575, masked mode, all sites -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data

theorem masked_492 : rangeOk (branchAt (read sites) true) 1 492 = true := by decide +kernel
theorem masked_493 : rangeOk (branchAt (read sites) true) 1 493 = true := by decide +kernel
theorem masked_494 : rangeOk (branchAt (read sites) true) 27 494 = true := by decide +kernel
theorem masked_521 : rangeOk (branchAt (read sites) true) 19 521 = true := by decide +kernel
theorem masked_540 : rangeOk (branchAt (read sites) true) 15 540 = true := by decide +kernel
theorem masked_555 : rangeOk (branchAt (read sites) true) 12 555 = true := by decide +kernel
theorem masked_567 : rangeOk (branchAt (read sites) true) 9 567 = true := by decide +kernel

end Domino.Motif.Bind.Rule.Lanes.Data
