module

public import Growth1324.Lower.Finite.Sites.Walks.RealStore
public import Growth1324.Lower.Data.Sites.Labels.Table

/-! # Walks below the cuts 396 to 420, exact mode, all sites -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data

theorem exact_396 : rangeOk (branchAt (read sites) false) 4 396 = true := by decide +kernel
theorem exact_400 : rangeOk (branchAt (read sites) false) 2 400 = true := by decide +kernel
theorem exact_402 : rangeOk (branchAt (read sites) false) 4 402 = true := by decide +kernel
theorem exact_406 : rangeOk (branchAt (read sites) false) 3 406 = true := by decide +kernel
theorem exact_409 : rangeOk (branchAt (read sites) false) 2 409 = true := by decide +kernel
theorem exact_411 : rangeOk (branchAt (read sites) false) 4 411 = true := by decide +kernel
theorem exact_415 : rangeOk (branchAt (read sites) false) 4 415 = true := by decide +kernel
theorem exact_419 : rangeOk (branchAt (read sites) false) 2 419 = true := by decide +kernel

end Domino.Motif.Bind.Rule.Lanes.Data
