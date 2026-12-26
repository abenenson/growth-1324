import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 49 of 128, ranks 200683 to 202050. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_049_0 : joinScan keyJoint noMark 200683 [⟨0,85⟩] = some 469 := by
  rw [key_quick]
  decide +kernel

theorem key_049_1 : joinScan keyJoint noMark 201363 [⟨0,86⟩] = some 483 := by
  rw [key_quick]
  decide +kernel

end PriceKey
