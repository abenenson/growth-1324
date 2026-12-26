module

public import Growth1324.Lower.Finite.Labels.AllLabels

/-! Labels 0 to 4095 and the step to label 4096. One check at a time, so that memory is returned in between. -/
set_option Elab.async false
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real

theorem walk0a : climb key 1024 0 = true := by decide +kernel
theorem walk0b : climb key 1024 1024 = true := by decide +kernel
theorem walk0c : climb key 1024 2048 = true := by decide +kernel
theorem walk0d : climb key 1024 3072 = true := by decide +kernel

theorem rising0 : Rising key 0 4096 :=
  (climb_sound walk0a).trans <| (climb_sound walk0b).trans <| (climb_sound walk0c).trans <| climb_sound walk0d

end Domino.Motif.Bind.Rule.Real
