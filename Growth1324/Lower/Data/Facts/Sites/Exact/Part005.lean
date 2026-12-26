module

public import Growth1324.Lower.Finite.Sites.Walks.RealStore
public import Growth1324.Lower.Data.Sites.Labels.Table

/-! # Walks below the cuts 421 to 438, exact mode, all sites -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data

theorem exact_421 : rangeOk (branchAt (read sites) false) 3 421 = true := by decide +kernel
theorem exact_424 : rangeOk (branchAt (read sites) false) 2 424 = true := by decide +kernel
theorem exact_426 : rangeOk (branchAt (read sites) false) 2 426 = true := by decide +kernel
theorem exact_428 : rangeOk (branchAt (read sites) false) 1 428 = true := by decide +kernel
theorem exact_429 : rangeOk (branchAt (read sites) false) 1 429 = true := by decide +kernel
theorem exact_430 : rangeOk (branchAt (read sites) false) 2 430 = true := by decide +kernel
theorem exact_432 : rangeOk (branchAt (read sites) false) 3 432 = true := by decide +kernel
theorem exact_435 : rangeOk (branchAt (read sites) false) 2 435 = true := by decide +kernel
theorem exact_437 : rangeOk (branchAt (read sites) false) 2 437 = true := by decide +kernel

end Domino.Motif.Bind.Rule.Lanes.Data
