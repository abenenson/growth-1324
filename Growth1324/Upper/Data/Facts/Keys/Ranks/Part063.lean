import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 20 of 128, ranks 83277 to 84636. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_020_2 : joinScan keyJoint noMark 83277 [⟨0,85⟩] = some 497 := by
  rw [key_quick]
  decide +kernel

theorem key_020_3 : joinScan keyJoint noMark 83957 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

end PriceKey
