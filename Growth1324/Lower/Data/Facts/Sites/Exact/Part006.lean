module

public import Growth1324.Lower.Finite.Sites.Walks.RealStore
public import Growth1324.Lower.Data.Sites.Labels.Table

/-! # Walks below the cuts 439 to 469, exact mode, all sites -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data

theorem exact_439 : rangeOk (branchAt (read sites) false) 5 439 = true := by decide +kernel
theorem exact_444 : rangeOk (branchAt (read sites) false) 2 444 = true := by decide +kernel
theorem exact_446 : rangeOk (branchAt (read sites) false) 2 446 = true := by decide +kernel
theorem exact_448 : rangeOk (branchAt (read sites) false) 2 448 = true := by decide +kernel
theorem exact_450 : rangeOk (branchAt (read sites) false) 1 450 = true := by decide +kernel
theorem exact_451 : rangeOk (branchAt (read sites) false) 1 451 = true := by decide +kernel
theorem exact_452 : rangeOk (branchAt (read sites) false) 10 452 = true := by decide +kernel
theorem exact_462 : rangeOk (branchAt (read sites) false) 8 462 = true := by decide +kernel

end Domino.Motif.Bind.Rule.Lanes.Data
