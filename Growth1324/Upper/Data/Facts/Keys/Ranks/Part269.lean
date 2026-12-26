import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 88 of 128, ranks 361795 to 363154. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_088_2 : joinScan keyJoint noMark 361795 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_088_3 : joinScan keyJoint noMark 362475 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

end PriceKey
