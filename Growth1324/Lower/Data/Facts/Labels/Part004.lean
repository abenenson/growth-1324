module

public import Growth1324.Lower.Finite.Labels.AllLabels

/-! Labels 16384 to 20479 and the step to label 20480. One check at a time, so that memory is returned in between. -/
set_option Elab.async false
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real

theorem walk4a : climb key 1024 16384 = true := by decide +kernel
theorem walk4b : climb key 1024 17408 = true := by decide +kernel
theorem walk4c : climb key 1024 18432 = true := by decide +kernel
theorem walk4d : climb key 1024 19456 = true := by decide +kernel

theorem rising4 : Rising key 16384 20480 :=
  (climb_sound walk4a).trans <| (climb_sound walk4b).trans <| (climb_sound walk4c).trans <| climb_sound walk4d

end Domino.Motif.Bind.Rule.Real
