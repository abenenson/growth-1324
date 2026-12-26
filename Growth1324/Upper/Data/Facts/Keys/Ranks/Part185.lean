import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 60 of 128, ranks 247107 to 248466. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_060_2 : joinScan keyJoint noMark 247107 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

theorem key_060_3 : joinScan keyJoint noMark 247787 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

end PriceKey
