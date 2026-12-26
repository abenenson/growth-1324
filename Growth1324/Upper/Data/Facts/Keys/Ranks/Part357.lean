import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 117 of 128, ranks 480424 to 481815. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_117_2 : joinScan keyJoint noMark 480424 [⟨80,57⟩] = some 388 := by
  rw [key_quick]
  decide +kernel

theorem key_117_3 : joinScan keyJoint noMark 480960 [⟨0,107⟩] = some 658 := by
  rw [key_quick]
  decide +kernel

end PriceKey
