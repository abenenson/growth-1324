module

public import Growth1324.Lower.Finite.Sites.Walks.RealStore
public import Growth1324.Lower.Data.Sites.Labels.Table

/-! # Walks below the cuts 439 to 469, masked mode, all sites -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data

theorem masked_439 : rangeOk (branchAt (read sites) true) 5 439 = true := by decide +kernel
theorem masked_444 : rangeOk (branchAt (read sites) true) 2 444 = true := by decide +kernel
theorem masked_446 : rangeOk (branchAt (read sites) true) 2 446 = true := by decide +kernel
theorem masked_448 : rangeOk (branchAt (read sites) true) 2 448 = true := by decide +kernel
theorem masked_450 : rangeOk (branchAt (read sites) true) 1 450 = true := by decide +kernel
theorem masked_451 : rangeOk (branchAt (read sites) true) 1 451 = true := by decide +kernel
theorem masked_452 : rangeOk (branchAt (read sites) true) 10 452 = true := by decide +kernel
theorem masked_462 : rangeOk (branchAt (read sites) true) 8 462 = true := by decide +kernel

end Domino.Motif.Bind.Rule.Lanes.Data
