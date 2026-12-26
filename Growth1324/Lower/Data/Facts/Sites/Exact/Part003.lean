module

public import Growth1324.Lower.Finite.Sites.Walks.RealStore
public import Growth1324.Lower.Data.Sites.Labels.Table

/-! # Walks below the cuts 357 to 395, exact mode, all sites -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data

theorem exact_357 : rangeOk (branchAt (read sites) false) 3 357 = true := by decide +kernel
theorem exact_360 : rangeOk (branchAt (read sites) false) 2 360 = true := by decide +kernel
theorem exact_362 : rangeOk (branchAt (read sites) false) 7 362 = true := by decide +kernel
theorem exact_369 : rangeOk (branchAt (read sites) false) 7 369 = true := by decide +kernel
theorem exact_376 : rangeOk (branchAt (read sites) false) 5 376 = true := by decide +kernel
theorem exact_381 : rangeOk (branchAt (read sites) false) 6 381 = true := by decide +kernel
theorem exact_387 : rangeOk (branchAt (read sites) false) 5 387 = true := by decide +kernel
theorem exact_392 : rangeOk (branchAt (read sites) false) 4 392 = true := by decide +kernel

end Domino.Motif.Bind.Rule.Lanes.Data
