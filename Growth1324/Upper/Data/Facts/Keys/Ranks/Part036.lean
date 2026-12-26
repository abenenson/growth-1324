import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 11 of 128, ranks 46413 to 47772. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_011_2 : joinScan keyJoint noMark 46413 [⟨0,85⟩] = some 469 := by
  rw [key_quick]
  decide +kernel

theorem key_011_3 : joinScan keyJoint noMark 47093 [⟨0,85⟩] = some 420 := by
  rw [key_quick]
  decide +kernel

end PriceKey
