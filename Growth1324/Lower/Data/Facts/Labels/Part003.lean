module

public import Growth1324.Lower.Finite.Labels.AllLabels

/-! Labels 12288 to 16383 and the step to label 16384. One check at a time, so that memory is returned in between. -/
set_option Elab.async false
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real

theorem walk3a : climb key 1024 12288 = true := by decide +kernel
theorem walk3b : climb key 1024 13312 = true := by decide +kernel
theorem walk3c : climb key 1024 14336 = true := by decide +kernel
theorem walk3d : climb key 1024 15360 = true := by decide +kernel

theorem rising3 : Rising key 12288 16384 :=
  (climb_sound walk3a).trans <| (climb_sound walk3b).trans <| (climb_sound walk3c).trans <| climb_sound walk3d

end Domino.Motif.Bind.Rule.Real
