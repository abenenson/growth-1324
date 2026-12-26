import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 49 of 128, ranks 202051 to 203410. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_049_2 : joinScan keyJoint noMark 202051 [⟨0,85⟩] = some 420 := by
  rw [key_quick]
  decide +kernel

theorem key_049_3 : joinScan keyJoint noMark 202731 [⟨0,85⟩] = some 469 := by
  rw [key_quick]
  decide +kernel

end PriceKey
