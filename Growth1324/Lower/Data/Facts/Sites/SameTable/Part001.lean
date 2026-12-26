module

public import Growth1324.Lower.Data.Sites.Chains
public import Growth1324.Lower.Data.Runs.KeptSums
public import Growth1324.Lower.Finite.Runs.PlaceSums

/-! # The kept sums of places 20000 to 39999, by places and by codes -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data
open KeepStore (walkQ equals Stored)

theorem same5 : walkQ KeepStore.kept Rule.Real.nameAt (equals keep) 4000 20000 = true := by decide +kernel
theorem same6 : walkQ KeepStore.kept Rule.Real.nameAt (equals keep) 4000 24000 = true := by decide +kernel
theorem same7 : walkQ KeepStore.kept Rule.Real.nameAt (equals keep) 4000 28000 = true := by decide +kernel
theorem same8 : walkQ KeepStore.kept Rule.Real.nameAt (equals keep) 4000 32000 = true := by decide +kernel
theorem same9 : walkQ KeepStore.kept Rule.Real.nameAt (equals keep) 4000 36000 = true := by decide +kernel

end Domino.Motif.Bind.Rule.Lanes.Data
