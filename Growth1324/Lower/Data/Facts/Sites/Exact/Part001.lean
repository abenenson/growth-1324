module

public import Growth1324.Lower.Finite.Sites.Walks.RealStore
public import Growth1324.Lower.Data.Sites.Labels.Table

/-! # Walks below the cuts 269 to 320, exact mode, all sites -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data

theorem exact_269 : rangeOk (branchAt (read sites) false) 10 269 = true := by decide +kernel
theorem exact_279 : rangeOk (branchAt (read sites) false) 10 279 = true := by decide +kernel
theorem exact_289 : rangeOk (branchAt (read sites) false) 9 289 = true := by decide +kernel
theorem exact_298 : rangeOk (branchAt (read sites) false) 6 298 = true := by decide +kernel
theorem exact_304 : rangeOk (branchAt (read sites) false) 6 304 = true := by decide +kernel
theorem exact_310 : rangeOk (branchAt (read sites) false) 4 310 = true := by decide +kernel
theorem exact_314 : rangeOk (branchAt (read sites) false) 7 314 = true := by decide +kernel

end Domino.Motif.Bind.Rule.Lanes.Data
