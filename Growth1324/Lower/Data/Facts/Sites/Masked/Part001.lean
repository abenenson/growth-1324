module

public import Growth1324.Lower.Finite.Sites.Walks.RealStore
public import Growth1324.Lower.Data.Sites.Labels.Table

/-! # Walks below the cuts 269 to 320, masked mode, all sites -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data

theorem masked_269 : rangeOk (branchAt (read sites) true) 10 269 = true := by decide +kernel
theorem masked_279 : rangeOk (branchAt (read sites) true) 10 279 = true := by decide +kernel
theorem masked_289 : rangeOk (branchAt (read sites) true) 9 289 = true := by decide +kernel
theorem masked_298 : rangeOk (branchAt (read sites) true) 6 298 = true := by decide +kernel
theorem masked_304 : rangeOk (branchAt (read sites) true) 6 304 = true := by decide +kernel
theorem masked_310 : rangeOk (branchAt (read sites) true) 4 310 = true := by decide +kernel
theorem masked_314 : rangeOk (branchAt (read sites) true) 7 314 = true := by decide +kernel

end Domino.Motif.Bind.Rule.Lanes.Data
