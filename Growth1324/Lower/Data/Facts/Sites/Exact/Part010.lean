module

public import Growth1324.Lower.Finite.Sites.Walks.RealStore
public import Growth1324.Lower.Data.Sites.Labels.Table

/-! # Walks below the cuts 613 to 625, exact mode, all sites -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data

theorem exact_613 : rangeOk (branchAt (read sites) false) 4 613 = true := by decide +kernel
theorem exact_617 : rangeOk (branchAt (read sites) false) 3 617 = true := by decide +kernel
theorem exact_620 : rangeOk (branchAt (read sites) false) 1 620 = true := by decide +kernel
theorem exact_621 : rangeOk (branchAt (read sites) false) 1 621 = true := by decide +kernel
theorem exact_622 : rangeOk (branchAt (read sites) false) 1 622 = true := by decide +kernel
theorem exact_623 : rangeOk (branchAt (read sites) false) 1 623 = true := by decide +kernel
theorem exact_624 : rangeOk (branchAt (read sites) false) 1 624 = true := by decide +kernel
theorem exact_625 : rangeOk (branchAt (read sites) false) 1 625 = true := by decide +kernel

end Domino.Motif.Bind.Rule.Lanes.Data
