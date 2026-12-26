import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 16 of 128, ranks 65525 to 66892. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_016_0 : joinScan keyJoint noMark 65525 [⟨0,85⟩] = some 413 := by
  rw [key_quick]
  decide +kernel

theorem key_016_1 : joinScan keyJoint noMark 66205 [⟨0,86⟩] = some 532 := by
  rw [key_quick]
  decide +kernel

end PriceKey
