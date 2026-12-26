import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 65 of 128, ranks 267587 to 268946. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_065_2 : joinScan keyJoint noMark 267587 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_065_3 : joinScan keyJoint noMark 268267 [⟨0,85⟩] = some 420 := by
  rw [key_quick]
  decide +kernel

end PriceKey
