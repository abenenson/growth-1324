module

public import Growth1324.Lower.Finite.Labels.AllLabels

/-! Labels 20480 to 24575 and the step to label 24576. One check at a time, so that memory is returned in between. -/
set_option Elab.async false
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real

theorem walk5a : climb key 1024 20480 = true := by decide +kernel
theorem walk5b : climb key 1024 21504 = true := by decide +kernel
theorem walk5c : climb key 1024 22528 = true := by decide +kernel
theorem walk5d : climb key 1024 23552 = true := by decide +kernel

theorem rising5 : Rising key 20480 24576 :=
  (climb_sound walk5a).trans <| (climb_sound walk5b).trans <| (climb_sound walk5c).trans <| climb_sound walk5d

end Domino.Motif.Bind.Rule.Real
