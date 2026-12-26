import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 73 of 128, ranks 300355 to 301714. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_073_2 : joinScan keyJoint noMark 300355 [⟨0,85⟩] = some 434 := by
  rw [key_quick]
  decide +kernel

theorem key_073_3 : joinScan keyJoint noMark 301035 [⟨0,85⟩] = some 371 := by
  rw [key_quick]
  decide +kernel

end PriceKey
