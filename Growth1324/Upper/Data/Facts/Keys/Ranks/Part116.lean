import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 38 of 128, ranks 155629 to 156996. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_038_0 : joinScan keyJoint noMark 155629 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_038_1 : joinScan keyJoint noMark 156309 [⟨0,86⟩] = some 602 := by
  rw [key_quick]
  decide +kernel

end PriceKey
