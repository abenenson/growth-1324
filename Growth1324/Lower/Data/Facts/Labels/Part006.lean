module

public import Growth1324.Lower.Finite.Labels.AllLabels

/-! Labels 24576 to 28671 and the step to label 28672. One check at a time, so that memory is returned in between. -/
set_option Elab.async false
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real

theorem walk6a : climb key 1024 24576 = true := by decide +kernel
theorem walk6b : climb key 1024 25600 = true := by decide +kernel
theorem walk6c : climb key 1024 26624 = true := by decide +kernel
theorem walk6d : climb key 1024 27648 = true := by decide +kernel

theorem rising6 : Rising key 24576 28672 :=
  (climb_sound walk6a).trans <| (climb_sound walk6b).trans <| (climb_sound walk6c).trans <| climb_sound walk6d

end Domino.Motif.Bind.Rule.Real
