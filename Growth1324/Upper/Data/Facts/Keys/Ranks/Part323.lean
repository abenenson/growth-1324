import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 106 of 128, ranks 435771 to 436586. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_106_2 : joinScan keyJoint noMark 435771 [⟨0,102⟩] = some 714 := by
  rw [key_quick]
  decide +kernel

end PriceKey
