module

public import Growth1324.Lower.Finite.Sites.Walks.RealStore
public import Growth1324.Lower.Data.Sites.Labels.Table

/-! # Walks below the cuts 396 to 420, masked mode, all sites -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data

theorem masked_396 : rangeOk (branchAt (read sites) true) 4 396 = true := by decide +kernel
theorem masked_400 : rangeOk (branchAt (read sites) true) 2 400 = true := by decide +kernel
theorem masked_402 : rangeOk (branchAt (read sites) true) 4 402 = true := by decide +kernel
theorem masked_406 : rangeOk (branchAt (read sites) true) 3 406 = true := by decide +kernel
theorem masked_409 : rangeOk (branchAt (read sites) true) 2 409 = true := by decide +kernel
theorem masked_411 : rangeOk (branchAt (read sites) true) 4 411 = true := by decide +kernel
theorem masked_415 : rangeOk (branchAt (read sites) true) 4 415 = true := by decide +kernel
theorem masked_419 : rangeOk (branchAt (read sites) true) 2 419 = true := by decide +kernel

end Domino.Motif.Bind.Rule.Lanes.Data
