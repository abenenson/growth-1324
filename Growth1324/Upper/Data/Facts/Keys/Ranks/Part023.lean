import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 7 of 128, ranks 28661 to 30028. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_007_0 : joinScan keyJoint noMark 28661 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_007_1 : joinScan keyJoint noMark 29341 [⟨0,86⟩] = some 602 := by
  rw [key_quick]
  decide +kernel

end PriceKey
