import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 78 of 128, ranks 319467 to 320834. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_078_0 : joinScan keyJoint noMark 319467 [⟨0,85⟩] = some 504 := by
  rw [key_quick]
  decide +kernel

theorem key_078_1 : joinScan keyJoint noMark 320147 [⟨0,86⟩] = some 532 := by
  rw [key_quick]
  decide +kernel

end PriceKey
