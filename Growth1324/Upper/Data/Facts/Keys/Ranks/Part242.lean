import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 79 of 128, ranks 324931 to 326290. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_079_2 : joinScan keyJoint noMark 324931 [⟨0,85⟩] = some 168 := by
  rw [key_quick]
  decide +kernel

theorem key_079_3 : joinScan keyJoint noMark 325611 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

end PriceKey
