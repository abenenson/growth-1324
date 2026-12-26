module

public import Growth1324.Lower.Finite.Labels.AllLabels

/-! Labels 57344 to 59999, the last ones. One check at a time, so that memory is returned in between. -/
set_option Elab.async false
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real

theorem walk14a : climb key 1024 57344 = true := by decide +kernel
theorem walk14b : climb key 1024 58368 = true := by decide +kernel
theorem walk14c : climb key 607 59392 = true := by decide +kernel

theorem rising14 : Rising key 57344 59999 :=
  (climb_sound walk14a).trans <| (climb_sound walk14b).trans <| climb_sound walk14c

end Domino.Motif.Bind.Rule.Real
