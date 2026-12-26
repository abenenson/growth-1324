import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 1 of 128, ranks 4089 to 5443. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_001_0 : joinScan keyJoint noMark 4089 [⟨0,135⟩,⟨29,0⟩] = some 939 := by
  rw [key_quick]
  decide +kernel

theorem key_001_1 : joinScan keyJoint noMark 5198 [⟨246,0⟩] = some 246 := by
  rw [key_quick]
  decide +kernel

end PriceKey
