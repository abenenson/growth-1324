module

public import Growth1324.Lower.Finite.Labels.AllLabels

/-! Labels 40960 to 45055 and the step to label 45056. One check at a time, so that memory is returned in between. -/
set_option Elab.async false
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real

theorem walk10a : climb key 1024 40960 = true := by decide +kernel
theorem walk10b : climb key 1024 41984 = true := by decide +kernel
theorem walk10c : climb key 1024 43008 = true := by decide +kernel
theorem walk10d : climb key 1024 44032 = true := by decide +kernel

theorem rising10 : Rising key 40960 45056 :=
  (climb_sound walk10a).trans <| (climb_sound walk10b).trans <| (climb_sound walk10c).trans <| climb_sound walk10d

end Domino.Motif.Bind.Rule.Real
