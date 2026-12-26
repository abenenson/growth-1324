module

public import Growth1324.Lower.Finite.Sites.Walks.RealStore
public import Growth1324.Lower.Data.Sites.Labels.Table

/-! # Walks below the cuts 357 to 395, masked mode, all sites -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data

theorem masked_357 : rangeOk (branchAt (read sites) true) 3 357 = true := by decide +kernel
theorem masked_360 : rangeOk (branchAt (read sites) true) 2 360 = true := by decide +kernel
theorem masked_362 : rangeOk (branchAt (read sites) true) 7 362 = true := by decide +kernel
theorem masked_369 : rangeOk (branchAt (read sites) true) 7 369 = true := by decide +kernel
theorem masked_376 : rangeOk (branchAt (read sites) true) 5 376 = true := by decide +kernel
theorem masked_381 : rangeOk (branchAt (read sites) true) 6 381 = true := by decide +kernel
theorem masked_387 : rangeOk (branchAt (read sites) true) 5 387 = true := by decide +kernel
theorem masked_392 : rangeOk (branchAt (read sites) true) 4 392 = true := by decide +kernel

end Domino.Motif.Bind.Rule.Lanes.Data
