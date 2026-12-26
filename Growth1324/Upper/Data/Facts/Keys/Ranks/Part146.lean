import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 47 of 128, ranks 193859 to 195218. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_047_2 : joinScan keyJoint noMark 193859 [⟨0,85⟩] = some 420 := by
  rw [key_quick]
  decide +kernel

theorem key_047_3 : joinScan keyJoint noMark 194539 [⟨0,85⟩] = some 469 := by
  rw [key_quick]
  decide +kernel

end PriceKey
