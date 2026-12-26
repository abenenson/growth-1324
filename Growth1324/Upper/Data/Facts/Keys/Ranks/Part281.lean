import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 92 of 128, ranks 377997 to 379452. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_092_2 : joinScan keyJoint noMark 377997 [⟨0,91⟩] = some 462 := by
  rw [key_quick]
  decide +kernel

theorem key_092_3 : joinScan keyJoint noMark 378725 [⟨0,91⟩] = some 462 := by
  rw [key_quick]
  decide +kernel

end PriceKey
