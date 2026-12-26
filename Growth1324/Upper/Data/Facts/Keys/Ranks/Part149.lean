import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 48 of 128, ranks 197955 to 199314. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_048_2 : joinScan keyJoint noMark 197955 [⟨0,85⟩] = some 420 := by
  rw [key_quick]
  decide +kernel

theorem key_048_3 : joinScan keyJoint noMark 198635 [⟨0,85⟩] = some 469 := by
  rw [key_quick]
  decide +kernel

end PriceKey
