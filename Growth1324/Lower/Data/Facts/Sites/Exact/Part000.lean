module

public import Growth1324.Lower.Finite.Sites.Walks.RealStore
public import Growth1324.Lower.Data.Sites.Labels.Table

/-! # Walks below the cuts 197 to 268, exact mode, all sites -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data

theorem exact_197 : rangeOk (branchAt (read sites) false) 15 197 = true := by decide +kernel
theorem exact_212 : rangeOk (branchAt (read sites) false) 13 212 = true := by decide +kernel
theorem exact_225 : rangeOk (branchAt (read sites) false) 11 225 = true := by decide +kernel
theorem exact_236 : rangeOk (branchAt (read sites) false) 11 236 = true := by decide +kernel
theorem exact_247 : rangeOk (branchAt (read sites) false) 10 247 = true := by decide +kernel
theorem exact_257 : rangeOk (branchAt (read sites) false) 6 257 = true := by decide +kernel
theorem exact_263 : rangeOk (branchAt (read sites) false) 6 263 = true := by decide +kernel

end Domino.Motif.Bind.Rule.Lanes.Data
