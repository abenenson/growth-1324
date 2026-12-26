import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 65 of 128, ranks 266219 to 267586. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_065_0 : joinScan keyJoint noMark 266219 [⟨0,85⟩] = some 420 := by
  rw [key_quick]
  decide +kernel

theorem key_065_1 : joinScan keyJoint noMark 266899 [⟨0,86⟩] = some 427 := by
  rw [key_quick]
  decide +kernel

end PriceKey
