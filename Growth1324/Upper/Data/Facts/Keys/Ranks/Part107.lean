import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 35 of 128, ranks 143341 to 144708. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_035_0 : joinScan keyJoint noMark 143341 [⟨0,85⟩] = some 553 := by
  rw [key_quick]
  decide +kernel

theorem key_035_1 : joinScan keyJoint noMark 144021 [⟨0,86⟩] = some 567 := by
  rw [key_quick]
  decide +kernel

end PriceKey
