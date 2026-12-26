module

public import Growth1324.Lower.Finite.Sites.Walks.RealStore
public import Growth1324.Lower.Data.Sites.Labels.Table

/-! # Walks below the cuts 470 to 491, exact mode, all sites -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data

theorem exact_470 : rangeOk (branchAt (read sites) false) 5 470 = true := by decide +kernel
theorem exact_475 : rangeOk (branchAt (read sites) false) 3 475 = true := by decide +kernel
theorem exact_478 : rangeOk (branchAt (read sites) false) 1 478 = true := by decide +kernel
theorem exact_479 : rangeOk (branchAt (read sites) false) 2 479 = true := by decide +kernel
theorem exact_481 : rangeOk (branchAt (read sites) false) 4 481 = true := by decide +kernel
theorem exact_485 : rangeOk (branchAt (read sites) false) 3 485 = true := by decide +kernel
theorem exact_488 : rangeOk (branchAt (read sites) false) 1 488 = true := by decide +kernel
theorem exact_489 : rangeOk (branchAt (read sites) false) 2 489 = true := by decide +kernel
theorem exact_491 : rangeOk (branchAt (read sites) false) 1 491 = true := by decide +kernel

end Domino.Motif.Bind.Rule.Lanes.Data
