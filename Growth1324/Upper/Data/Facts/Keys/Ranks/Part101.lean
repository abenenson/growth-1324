import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 33 of 128, ranks 135149 to 136516. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_033_0 : joinScan keyJoint noMark 135149 [⟨0,85⟩] = some 490 := by
  rw [key_quick]
  decide +kernel

theorem key_033_1 : joinScan keyJoint noMark 135829 [⟨0,86⟩] = some 469 := by
  rw [key_quick]
  decide +kernel

end PriceKey
