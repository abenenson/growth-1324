module

public import Growth1324.Lower.Finite.Sites.Walks.RealStore
public import Growth1324.Lower.Data.Sites.Labels.Table

/-! # Walks below the cuts 470 to 491, masked mode, all sites -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data

theorem masked_470 : rangeOk (branchAt (read sites) true) 5 470 = true := by decide +kernel
theorem masked_475 : rangeOk (branchAt (read sites) true) 3 475 = true := by decide +kernel
theorem masked_478 : rangeOk (branchAt (read sites) true) 1 478 = true := by decide +kernel
theorem masked_479 : rangeOk (branchAt (read sites) true) 2 479 = true := by decide +kernel
theorem masked_481 : rangeOk (branchAt (read sites) true) 4 481 = true := by decide +kernel
theorem masked_485 : rangeOk (branchAt (read sites) true) 3 485 = true := by decide +kernel
theorem masked_488 : rangeOk (branchAt (read sites) true) 1 488 = true := by decide +kernel
theorem masked_489 : rangeOk (branchAt (read sites) true) 2 489 = true := by decide +kernel
theorem masked_491 : rangeOk (branchAt (read sites) true) 1 491 = true := by decide +kernel

end Domino.Motif.Bind.Rule.Lanes.Data
