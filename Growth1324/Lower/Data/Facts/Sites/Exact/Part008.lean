module

public import Growth1324.Lower.Finite.Sites.Walks.RealStore
public import Growth1324.Lower.Data.Sites.Labels.Table

/-! # Walks below the cuts 492 to 575, exact mode, all sites -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data

theorem exact_492 : rangeOk (branchAt (read sites) false) 1 492 = true := by decide +kernel
theorem exact_493 : rangeOk (branchAt (read sites) false) 1 493 = true := by decide +kernel
theorem exact_494 : rangeOk (branchAt (read sites) false) 27 494 = true := by decide +kernel
theorem exact_521 : rangeOk (branchAt (read sites) false) 19 521 = true := by decide +kernel
theorem exact_540 : rangeOk (branchAt (read sites) false) 15 540 = true := by decide +kernel
theorem exact_555 : rangeOk (branchAt (read sites) false) 12 555 = true := by decide +kernel
theorem exact_567 : rangeOk (branchAt (read sites) false) 9 567 = true := by decide +kernel

end Domino.Motif.Bind.Rule.Lanes.Data
