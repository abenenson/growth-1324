module

public import Growth1324.Lower.Data.Sites.Chains
public import Growth1324.Lower.Data.Runs.KeptSums
public import Growth1324.Lower.Finite.Runs.PlaceSums

/-! # The kept sums of places 40000 to 59999, by places and by codes -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data
open KeepStore (walkQ equals Stored)

theorem same10 : walkQ KeepStore.kept Rule.Real.nameAt (equals keep) 4000 40000 = true := by decide +kernel
theorem same11 : walkQ KeepStore.kept Rule.Real.nameAt (equals keep) 4000 44000 = true := by decide +kernel
theorem same12 : walkQ KeepStore.kept Rule.Real.nameAt (equals keep) 4000 48000 = true := by decide +kernel
theorem same13 : walkQ KeepStore.kept Rule.Real.nameAt (equals keep) 4000 52000 = true := by decide +kernel
theorem same14 : walkQ KeepStore.kept Rule.Real.nameAt (equals keep) 4000 56000 = true := by decide +kernel

end Domino.Motif.Bind.Rule.Lanes.Data
