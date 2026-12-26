import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 104 of 128, ranks 427323 to 428682. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_104_2 : joinScan keyJoint noMark 427323 [⟨0,85⟩] = some 546 := by
  rw [key_quick]
  decide +kernel

theorem key_104_3 : joinScan keyJoint noMark 428003 [⟨0,85⟩] = some 546 := by
  rw [key_quick]
  decide +kernel

end PriceKey
