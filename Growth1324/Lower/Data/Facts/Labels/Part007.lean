module

public import Growth1324.Lower.Finite.Labels.AllLabels

/-! Labels 28672 to 32767 and the step to label 32768. One check at a time, so that memory is returned in between. -/
set_option Elab.async false
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real

theorem walk7a : climb key 1024 28672 = true := by decide +kernel
theorem walk7b : climb key 1024 29696 = true := by decide +kernel
theorem walk7c : climb key 1024 30720 = true := by decide +kernel
theorem walk7d : climb key 1024 31744 = true := by decide +kernel

theorem rising7 : Rising key 28672 32768 :=
  (climb_sound walk7a).trans <| (climb_sound walk7b).trans <| (climb_sound walk7c).trans <| climb_sound walk7d

end Domino.Motif.Bind.Rule.Real
