module

public import Growth1324.Lower.Finite.Sites.Walks.RealStore
public import Growth1324.Lower.Data.Sites.Labels.Table

/-! # Walks below the cuts 421 to 438, masked mode, all sites -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data

theorem masked_421 : rangeOk (branchAt (read sites) true) 3 421 = true := by decide +kernel
theorem masked_424 : rangeOk (branchAt (read sites) true) 2 424 = true := by decide +kernel
theorem masked_426 : rangeOk (branchAt (read sites) true) 2 426 = true := by decide +kernel
theorem masked_428 : rangeOk (branchAt (read sites) true) 1 428 = true := by decide +kernel
theorem masked_429 : rangeOk (branchAt (read sites) true) 1 429 = true := by decide +kernel
theorem masked_430 : rangeOk (branchAt (read sites) true) 2 430 = true := by decide +kernel
theorem masked_432 : rangeOk (branchAt (read sites) true) 3 432 = true := by decide +kernel
theorem masked_435 : rangeOk (branchAt (read sites) true) 2 435 = true := by decide +kernel
theorem masked_437 : rangeOk (branchAt (read sites) true) 2 437 = true := by decide +kernel

end Domino.Motif.Bind.Rule.Lanes.Data
