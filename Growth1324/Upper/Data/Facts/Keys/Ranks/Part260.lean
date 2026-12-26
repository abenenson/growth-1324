import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 85 of 128, ranks 349507 to 350866. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_085_2 : joinScan keyJoint noMark 349507 [⟨0,85⟩] = some 175 := by
  rw [key_quick]
  decide +kernel

theorem key_085_3 : joinScan keyJoint noMark 350187 [⟨0,85⟩] = some 91 := by
  rw [key_quick]
  decide +kernel

end PriceKey
