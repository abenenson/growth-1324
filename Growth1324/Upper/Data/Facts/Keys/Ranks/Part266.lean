import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 87 of 128, ranks 357699 to 359058. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_087_2 : joinScan keyJoint noMark 357699 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_087_3 : joinScan keyJoint noMark 358379 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

end PriceKey
