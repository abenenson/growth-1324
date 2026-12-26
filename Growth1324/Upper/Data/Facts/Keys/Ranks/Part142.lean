import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 46 of 128, ranks 188395 to 189762. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_046_0 : joinScan keyJoint noMark 188395 [⟨0,85⟩] = some 322 := by
  rw [key_quick]
  decide +kernel

theorem key_046_1 : joinScan keyJoint noMark 189075 [⟨0,86⟩] = some 0 := by
  rw [key_quick]
  decide +kernel

end PriceKey
