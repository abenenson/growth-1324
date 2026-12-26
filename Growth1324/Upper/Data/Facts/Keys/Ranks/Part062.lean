import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 20 of 128, ranks 81909 to 83276. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_020_0 : joinScan keyJoint noMark 81909 [⟨0,85⟩] = some 581 := by
  rw [key_quick]
  decide +kernel

theorem key_020_1 : joinScan keyJoint noMark 82589 [⟨0,86⟩] = some 602 := by
  rw [key_quick]
  decide +kernel

end PriceKey
