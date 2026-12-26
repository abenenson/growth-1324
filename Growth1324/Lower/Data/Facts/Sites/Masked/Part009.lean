module

public import Growth1324.Lower.Finite.Sites.Walks.RealStore
public import Growth1324.Lower.Data.Sites.Labels.Table

/-! # Walks below the cuts 576 to 612, masked mode, all sites -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data

theorem masked_576 : rangeOk (branchAt (read sites) true) 5 576 = true := by decide +kernel
theorem masked_581 : rangeOk (branchAt (read sites) true) 2 581 = true := by decide +kernel
theorem masked_583 : rangeOk (branchAt (read sites) true) 5 583 = true := by decide +kernel
theorem masked_588 : rangeOk (branchAt (read sites) true) 9 588 = true := by decide +kernel
theorem masked_597 : rangeOk (branchAt (read sites) true) 7 597 = true := by decide +kernel
theorem masked_604 : rangeOk (branchAt (read sites) true) 5 604 = true := by decide +kernel
theorem masked_609 : rangeOk (branchAt (read sites) true) 2 609 = true := by decide +kernel
theorem masked_611 : rangeOk (branchAt (read sites) true) 2 611 = true := by decide +kernel

end Domino.Motif.Bind.Rule.Lanes.Data
