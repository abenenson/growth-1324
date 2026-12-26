import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 43 of 128, ranks 177475 to 178834. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_043_2 : joinScan keyJoint noMark 177475 [⟨0,85⟩] = some 420 := by
  rw [key_quick]
  decide +kernel

theorem key_043_3 : joinScan keyJoint noMark 178155 [⟨0,85⟩] = some 322 := by
  rw [key_quick]
  decide +kernel

end PriceKey
