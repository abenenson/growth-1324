import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 78 of 128, ranks 320835 to 322194. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_078_2 : joinScan keyJoint noMark 320835 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_078_3 : joinScan keyJoint noMark 321515 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

end PriceKey
