import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 18 of 128, ranks 75085 to 76444. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_018_2 : joinScan keyJoint noMark 75085 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_018_3 : joinScan keyJoint noMark 75765 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

end PriceKey
