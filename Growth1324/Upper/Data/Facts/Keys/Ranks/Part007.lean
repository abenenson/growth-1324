import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 2 of 128, ranks 9551 to 10910. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_002_2 : joinScan keyJoint noMark 9551 [⟨0,85⟩] = some 420 := by
  rw [key_quick]
  decide +kernel

theorem key_002_3 : joinScan keyJoint noMark 10231 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

end PriceKey
