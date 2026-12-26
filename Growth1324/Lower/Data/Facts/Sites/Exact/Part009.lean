module

public import Growth1324.Lower.Finite.Sites.Walks.RealStore
public import Growth1324.Lower.Data.Sites.Labels.Table

/-! # Walks below the cuts 576 to 612, exact mode, all sites -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data

theorem exact_576 : rangeOk (branchAt (read sites) false) 5 576 = true := by decide +kernel
theorem exact_581 : rangeOk (branchAt (read sites) false) 2 581 = true := by decide +kernel
theorem exact_583 : rangeOk (branchAt (read sites) false) 5 583 = true := by decide +kernel
theorem exact_588 : rangeOk (branchAt (read sites) false) 9 588 = true := by decide +kernel
theorem exact_597 : rangeOk (branchAt (read sites) false) 7 597 = true := by decide +kernel
theorem exact_604 : rangeOk (branchAt (read sites) false) 5 604 = true := by decide +kernel
theorem exact_609 : rangeOk (branchAt (read sites) false) 2 609 = true := by decide +kernel
theorem exact_611 : rangeOk (branchAt (read sites) false) 2 611 = true := by decide +kernel

end Domino.Motif.Bind.Rule.Lanes.Data
