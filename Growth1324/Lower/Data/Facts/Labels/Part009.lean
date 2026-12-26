module

public import Growth1324.Lower.Finite.Labels.AllLabels

/-! Labels 36864 to 40959 and the step to label 40960. One check at a time, so that memory is returned in between. -/
set_option Elab.async false
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real

theorem walk9a : climb key 1024 36864 = true := by decide +kernel
theorem walk9b : climb key 1024 37888 = true := by decide +kernel
theorem walk9c : climb key 1024 38912 = true := by decide +kernel
theorem walk9d : climb key 1024 39936 = true := by decide +kernel

theorem rising9 : Rising key 36864 40960 :=
  (climb_sound walk9a).trans <| (climb_sound walk9b).trans <| (climb_sound walk9c).trans <| climb_sound walk9d

end Domino.Motif.Bind.Rule.Real
