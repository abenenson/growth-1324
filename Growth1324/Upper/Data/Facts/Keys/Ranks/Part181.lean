import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 59 of 128, ranks 241643 to 243010. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_059_0 : joinScan keyJoint noMark 241643 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

theorem key_059_1 : joinScan keyJoint noMark 242323 [⟨0,86⟩] = some 532 := by
  rw [key_quick]
  decide +kernel

end PriceKey
