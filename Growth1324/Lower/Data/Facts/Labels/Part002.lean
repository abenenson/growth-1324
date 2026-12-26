module

public import Growth1324.Lower.Finite.Labels.AllLabels

/-! Labels 8192 to 12287 and the step to label 12288. One check at a time, so that memory is returned in between. -/
set_option Elab.async false
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real

theorem walk2a : climb key 1024 8192 = true := by decide +kernel
theorem walk2b : climb key 1024 9216 = true := by decide +kernel
theorem walk2c : climb key 1024 10240 = true := by decide +kernel
theorem walk2d : climb key 1024 11264 = true := by decide +kernel

theorem rising2 : Rising key 8192 12288 :=
  (climb_sound walk2a).trans <| (climb_sound walk2b).trans <| (climb_sound walk2c).trans <| climb_sound walk2d

end Domino.Motif.Bind.Rule.Real
