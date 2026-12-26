import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 82 of 128, ranks 337219 to 338578. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_082_2 : joinScan keyJoint noMark 337219 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_082_3 : joinScan keyJoint noMark 337899 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

end PriceKey
