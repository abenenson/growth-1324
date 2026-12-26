import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 58 of 128, ranks 237547 to 238914. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_058_0 : joinScan keyJoint noMark 237547 [⟨0,85⟩] = some 245 := by
  rw [key_quick]
  decide +kernel

theorem key_058_1 : joinScan keyJoint noMark 238227 [⟨0,86⟩] = some 532 := by
  rw [key_quick]
  decide +kernel

end PriceKey
