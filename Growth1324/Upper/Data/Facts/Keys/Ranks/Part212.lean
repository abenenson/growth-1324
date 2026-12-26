import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 69 of 128, ranks 283971 to 285330. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_069_2 : joinScan keyJoint noMark 283971 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_069_3 : joinScan keyJoint noMark 284651 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

end PriceKey
