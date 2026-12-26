import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 68 of 128, ranks 279875 to 281234. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_068_2 : joinScan keyJoint noMark 279875 [⟨0,85⟩] = some 329 := by
  rw [key_quick]
  decide +kernel

theorem key_068_3 : joinScan keyJoint noMark 280555 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

end PriceKey
