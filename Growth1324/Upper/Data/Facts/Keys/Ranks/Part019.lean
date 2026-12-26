import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 6 of 128, ranks 24567 to 25094. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_006_0 : joinScan keyJoint noMark 24567 [⟨264,0⟩] = some 264 := by
  rw [key_quick]
  decide +kernel

theorem key_006_1 : joinScan keyJoint noMark 24831 [⟨264,0⟩] = some 264 := by
  rw [key_quick]
  decide +kernel

end PriceKey
