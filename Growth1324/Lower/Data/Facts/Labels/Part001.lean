module

public import Growth1324.Lower.Finite.Labels.AllLabels

/-! Labels 4096 to 8191 and the step to label 8192. One check at a time, so that memory is returned in between. -/
set_option Elab.async false
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real

theorem walk1a : climb key 1024 4096 = true := by decide +kernel
theorem walk1b : climb key 1024 5120 = true := by decide +kernel
theorem walk1c : climb key 1024 6144 = true := by decide +kernel
theorem walk1d : climb key 1024 7168 = true := by decide +kernel

theorem rising1 : Rising key 4096 8192 :=
  (climb_sound walk1a).trans <| (climb_sound walk1b).trans <| (climb_sound walk1c).trans <| climb_sound walk1d

end Domino.Motif.Bind.Rule.Real
