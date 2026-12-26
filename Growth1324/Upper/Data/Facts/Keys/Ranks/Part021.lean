import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 6 of 128, ranks 25887 to 26678. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_006_5 : joinScan keyJoint noMark 25887 [⟨264,0⟩] = some 264 := by
  rw [key_quick]
  decide +kernel

theorem key_006_6 : joinScan keyJoint noMark 26151 [⟨264,0⟩] = some 264 := by
  rw [key_quick]
  decide +kernel

theorem key_006_7 : joinScan keyJoint noMark 26415 [⟨264,0⟩] = some 264 := by
  rw [key_quick]
  decide +kernel

end PriceKey
