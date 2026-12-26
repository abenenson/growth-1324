import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 111 of 128, ranks 455089 to 456774. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_111_2 : joinScan keyJoint noMark 455089 [⟨62,82⟩] = some 601 := by
  rw [key_quick]
  decide +kernel

theorem key_111_3 : joinScan keyJoint noMark 455807 [⟨0,121⟩] = some 637 := by
  rw [key_quick]
  decide +kernel

end PriceKey
