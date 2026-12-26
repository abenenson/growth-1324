module

public import Growth1324.Lower.Finite.Sites.Walks.RealStore
public import Growth1324.Lower.Data.Sites.Labels.Table

/-! # Walks below the cuts 321 to 356, exact mode, all sites -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data

theorem exact_321 : rangeOk (branchAt (read sites) false) 7 321 = true := by decide +kernel
theorem exact_328 : rangeOk (branchAt (read sites) false) 5 328 = true := by decide +kernel
theorem exact_333 : rangeOk (branchAt (read sites) false) 3 333 = true := by decide +kernel
theorem exact_336 : rangeOk (branchAt (read sites) false) 3 336 = true := by decide +kernel
theorem exact_339 : rangeOk (branchAt (read sites) false) 3 339 = true := by decide +kernel
theorem exact_342 : rangeOk (branchAt (read sites) false) 4 342 = true := by decide +kernel
theorem exact_346 : rangeOk (branchAt (read sites) false) 4 346 = true := by decide +kernel
theorem exact_350 : rangeOk (branchAt (read sites) false) 7 350 = true := by decide +kernel

end Domino.Motif.Bind.Rule.Lanes.Data
