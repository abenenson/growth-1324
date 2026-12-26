import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 46 of 128, ranks 189763 to 191122. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_046_2 : joinScan keyJoint noMark 189763 [⟨0,85⟩] = some 364 := by
  rw [key_quick]
  decide +kernel

theorem key_046_3 : joinScan keyJoint noMark 190443 [⟨0,85⟩] = some 469 := by
  rw [key_quick]
  decide +kernel

end PriceKey
