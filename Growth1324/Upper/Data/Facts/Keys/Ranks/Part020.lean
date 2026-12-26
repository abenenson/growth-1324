import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 6 of 128, ranks 25095 to 25886. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_006_2 : joinScan keyJoint noMark 25095 [⟨264,0⟩] = some 264 := by
  rw [key_quick]
  decide +kernel

theorem key_006_3 : joinScan keyJoint noMark 25359 [⟨264,0⟩] = some 264 := by
  rw [key_quick]
  decide +kernel

theorem key_006_4 : joinScan keyJoint noMark 25623 [⟨264,0⟩] = some 264 := by
  rw [key_quick]
  decide +kernel

end PriceKey
