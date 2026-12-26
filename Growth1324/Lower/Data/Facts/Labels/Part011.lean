module

public import Growth1324.Lower.Finite.Labels.AllLabels

/-! Labels 45056 to 49151 and the step to label 49152. One check at a time, so that memory is returned in between. -/
set_option Elab.async false
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real

theorem walk11a : climb key 1024 45056 = true := by decide +kernel
theorem walk11b : climb key 1024 46080 = true := by decide +kernel
theorem walk11c : climb key 1024 47104 = true := by decide +kernel
theorem walk11d : climb key 1024 48128 = true := by decide +kernel

theorem rising11 : Rising key 45056 49152 :=
  (climb_sound walk11a).trans <| (climb_sound walk11b).trans <| (climb_sound walk11c).trans <| climb_sound walk11d

end Domino.Motif.Bind.Rule.Real
