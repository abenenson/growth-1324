import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 86 of 128, ranks 353603 to 354962. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_086_2 : joinScan keyJoint noMark 353603 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_086_3 : joinScan keyJoint noMark 354283 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

end PriceKey
