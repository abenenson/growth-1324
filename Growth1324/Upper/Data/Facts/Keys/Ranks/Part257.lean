import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 84 of 128, ranks 345411 to 346770. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_084_2 : joinScan keyJoint noMark 345411 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_084_3 : joinScan keyJoint noMark 346091 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

end PriceKey
