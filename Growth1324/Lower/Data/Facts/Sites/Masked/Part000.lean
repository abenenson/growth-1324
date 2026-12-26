module

public import Growth1324.Lower.Finite.Sites.Walks.RealStore
public import Growth1324.Lower.Data.Sites.Labels.Table

/-! # Walks below the cuts 197 to 268, masked mode, all sites -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data

theorem masked_197 : rangeOk (branchAt (read sites) true) 15 197 = true := by decide +kernel
theorem masked_212 : rangeOk (branchAt (read sites) true) 13 212 = true := by decide +kernel
theorem masked_225 : rangeOk (branchAt (read sites) true) 11 225 = true := by decide +kernel
theorem masked_236 : rangeOk (branchAt (read sites) true) 11 236 = true := by decide +kernel
theorem masked_247 : rangeOk (branchAt (read sites) true) 10 247 = true := by decide +kernel
theorem masked_257 : rangeOk (branchAt (read sites) true) 6 257 = true := by decide +kernel
theorem masked_263 : rangeOk (branchAt (read sites) true) 6 263 = true := by decide +kernel

end Domino.Motif.Bind.Rule.Lanes.Data
