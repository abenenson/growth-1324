import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 34 of 128, ranks 139245 to 140612. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_034_0 : joinScan keyJoint noMark 139245 [⟨0,85⟩] = some 329 := by
  rw [key_quick]
  decide +kernel

theorem key_034_1 : joinScan keyJoint noMark 139925 [⟨0,86⟩] = some 532 := by
  rw [key_quick]
  decide +kernel

end PriceKey
