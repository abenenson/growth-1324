import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 22 of 128, ranks 91469 to 92828. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_022_2 : joinScan keyJoint noMark 91469 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_022_3 : joinScan keyJoint noMark 92149 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

end PriceKey
