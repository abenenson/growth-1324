import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 108 of 128, ranks 443701 to 445060. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_108_2 : joinScan keyJoint noMark 443701 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_108_3 : joinScan keyJoint noMark 444381 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

end PriceKey
