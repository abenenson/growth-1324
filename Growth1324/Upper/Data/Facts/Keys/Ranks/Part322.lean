import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 106 of 128, ranks 434147 to 435770. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_106_0 : joinScan keyJoint noMark 434147 [⟨0,102⟩] = some 714 := by
  rw [key_quick]
  decide +kernel

theorem key_106_1 : joinScan keyJoint noMark 434963 [⟨0,101⟩] = some 707 := by
  rw [key_quick]
  decide +kernel

end PriceKey
