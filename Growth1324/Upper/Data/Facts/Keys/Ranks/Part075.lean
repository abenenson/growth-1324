import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 24 of 128, ranks 100226 to 100984. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_024_2 : joinScan keyJoint noMark 100226 [⟨0,58⟩,⟨101,0⟩] = some 507 := by
  rw [key_quick]
  decide +kernel

theorem key_024_3 : joinScan keyJoint noMark 100791 [⟨194,0⟩] = some 194 := by
  rw [key_quick]
  decide +kernel

end PriceKey
