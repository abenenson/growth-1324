import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 28 of 128, ranks 116037 to 117396. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_028_2 : joinScan keyJoint noMark 116037 [⟨0,85⟩] = some 196 := by
  rw [key_quick]
  decide +kernel

theorem key_028_3 : joinScan keyJoint noMark 116717 [⟨0,85⟩] = some 357 := by
  rw [key_quick]
  decide +kernel

end PriceKey
