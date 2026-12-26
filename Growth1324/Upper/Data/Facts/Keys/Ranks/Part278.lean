import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 91 of 128, ranks 374040 to 376151. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_091_2 : joinScan keyJoint noMark 374040 [⟨0,132⟩] = some 756 := by
  rw [key_quick]
  decide +kernel

theorem key_091_3 : joinScan keyJoint noMark 375096 [⟨0,132⟩] = some 847 := by
  rw [key_quick]
  decide +kernel

end PriceKey
