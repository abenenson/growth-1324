import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 42 of 128, ranks 173379 to 174738. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_042_2 : joinScan keyJoint noMark 173379 [⟨0,85⟩] = some 420 := by
  rw [key_quick]
  decide +kernel

theorem key_042_3 : joinScan keyJoint noMark 174059 [⟨0,85⟩] = some 322 := by
  rw [key_quick]
  decide +kernel

end PriceKey
