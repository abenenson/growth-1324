import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 24 of 128, ranks 98290 to 100225. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_024_0 : joinScan keyJoint noMark 98290 [⟨0,121⟩] = some 686 := by
  rw [key_quick]
  decide +kernel

theorem key_024_1 : joinScan keyJoint noMark 99258 [⟨0,121⟩] = some 763 := by
  rw [key_quick]
  decide +kernel

end PriceKey
