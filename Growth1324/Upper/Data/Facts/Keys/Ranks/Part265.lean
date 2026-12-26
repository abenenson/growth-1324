import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 87 of 128, ranks 356331 to 357698. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_087_0 : joinScan keyJoint noMark 356331 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_087_1 : joinScan keyJoint noMark 357011 [⟨0,86⟩] = some 602 := by
  rw [key_quick]
  decide +kernel

end PriceKey
