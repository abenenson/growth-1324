import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 17 of 128, ranks 69621 to 70988. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_017_0 : joinScan keyJoint noMark 69621 [⟨0,85⟩] = some 511 := by
  rw [key_quick]
  decide +kernel

theorem key_017_1 : joinScan keyJoint noMark 70301 [⟨0,86⟩] = some 532 := by
  rw [key_quick]
  decide +kernel

end PriceKey
