import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 84 of 128, ranks 344043 to 345410. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_084_0 : joinScan keyJoint noMark 344043 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_084_1 : joinScan keyJoint noMark 344723 [⟨0,86⟩] = some 308 := by
  rw [key_quick]
  decide +kernel

end PriceKey
