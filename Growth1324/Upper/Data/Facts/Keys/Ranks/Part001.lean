import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 0 of 128, ranks 1227 to 1896. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_000_2 : joinScan keyJoint noMark 1227 [⟨219,0⟩] = some 219 := by
  rw [key_quick]
  decide +kernel

theorem key_000_3 : joinScan keyJoint noMark 1446 [⟨163,36⟩] = some 415 := by
  rw [key_quick]
  decide +kernel

end PriceKey
