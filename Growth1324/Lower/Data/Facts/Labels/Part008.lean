module

public import Growth1324.Lower.Finite.Labels.AllLabels

/-! Labels 32768 to 36863 and the step to label 36864. One check at a time, so that memory is returned in between. -/
set_option Elab.async false
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real

theorem walk8a : climb key 1024 32768 = true := by decide +kernel
theorem walk8b : climb key 1024 33792 = true := by decide +kernel
theorem walk8c : climb key 1024 34816 = true := by decide +kernel
theorem walk8d : climb key 1024 35840 = true := by decide +kernel

theorem rising8 : Rising key 32768 36864 :=
  (climb_sound walk8a).trans <| (climb_sound walk8b).trans <| (climb_sound walk8c).trans <| climb_sound walk8d

end Domino.Motif.Bind.Rule.Real
