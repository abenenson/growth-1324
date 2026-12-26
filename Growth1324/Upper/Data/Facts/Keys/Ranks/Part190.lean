import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 62 of 128, ranks 253931 to 255298. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_062_0 : joinScan keyJoint noMark 253931 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

theorem key_062_1 : joinScan keyJoint noMark 254611 [⟨0,86⟩] = some 532 := by
  rw [key_quick]
  decide +kernel

end PriceKey
