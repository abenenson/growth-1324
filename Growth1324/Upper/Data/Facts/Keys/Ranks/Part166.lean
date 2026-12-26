import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 54 of 128, ranks 221163 to 222530. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_054_0 : joinScan keyJoint noMark 221163 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

theorem key_054_1 : joinScan keyJoint noMark 221843 [⟨0,86⟩] = some 434 := by
  rw [key_quick]
  decide +kernel

end PriceKey
