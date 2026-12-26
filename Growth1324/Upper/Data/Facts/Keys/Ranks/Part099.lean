import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 32 of 128, ranks 132421 to 133780. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_032_2 : joinScan keyJoint noMark 132421 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_032_3 : joinScan keyJoint noMark 133101 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

end PriceKey
