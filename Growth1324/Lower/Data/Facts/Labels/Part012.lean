module

public import Growth1324.Lower.Finite.Labels.AllLabels

/-! Labels 49152 to 53247 and the step to label 53248. One check at a time, so that memory is returned in between. -/
set_option Elab.async false
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real

theorem walk12a : climb key 1024 49152 = true := by decide +kernel
theorem walk12b : climb key 1024 50176 = true := by decide +kernel
theorem walk12c : climb key 1024 51200 = true := by decide +kernel
theorem walk12d : climb key 1024 52224 = true := by decide +kernel

theorem rising12 : Rising key 49152 53248 :=
  (climb_sound walk12a).trans <| (climb_sound walk12b).trans <| (climb_sound walk12c).trans <| climb_sound walk12d

end Domino.Motif.Bind.Rule.Real
