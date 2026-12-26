import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 21 of 128, ranks 87373 to 88732. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_021_2 : joinScan keyJoint noMark 87373 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_021_3 : joinScan keyJoint noMark 88053 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

end PriceKey
