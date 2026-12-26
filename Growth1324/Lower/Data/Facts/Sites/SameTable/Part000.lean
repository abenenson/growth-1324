module

public import Growth1324.Lower.Data.Sites.Chains
public import Growth1324.Lower.Data.Runs.KeptSums
public import Growth1324.Lower.Finite.Runs.PlaceSums

/-! # The kept sums of places 0 to 19999, by places and by codes -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data
open KeepStore (walkQ equals Stored)

theorem same0 : walkQ KeepStore.kept Rule.Real.nameAt (equals keep) 4000 0 = true := by decide +kernel
theorem same1 : walkQ KeepStore.kept Rule.Real.nameAt (equals keep) 4000 4000 = true := by decide +kernel
theorem same2 : walkQ KeepStore.kept Rule.Real.nameAt (equals keep) 4000 8000 = true := by decide +kernel
theorem same3 : walkQ KeepStore.kept Rule.Real.nameAt (equals keep) 4000 12000 = true := by decide +kernel
theorem same4 : walkQ KeepStore.kept Rule.Real.nameAt (equals keep) 4000 16000 = true := by decide +kernel

end Domino.Motif.Bind.Rule.Lanes.Data
