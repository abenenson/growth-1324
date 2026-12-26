module

public import Growth1324.Lower.Finite.Labels.AllLabels

/-! Labels 53248 to 57343 and the step to label 57344. One check at a time, so that memory is returned in between. -/
set_option Elab.async false
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real

theorem walk13a : climb key 1024 53248 = true := by decide +kernel
theorem walk13b : climb key 1024 54272 = true := by decide +kernel
theorem walk13c : climb key 1024 55296 = true := by decide +kernel
theorem walk13d : climb key 1024 56320 = true := by decide +kernel

theorem rising13 : Rising key 53248 57344 :=
  (climb_sound walk13a).trans <| (climb_sound walk13b).trans <| (climb_sound walk13c).trans <| climb_sound walk13d

end Domino.Motif.Bind.Rule.Real
