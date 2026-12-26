import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 86 of 128, ranks 352235 to 353602. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_086_0 : joinScan keyJoint noMark 352235 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_086_1 : joinScan keyJoint noMark 352915 [⟨0,86⟩] = some 602 := by
  rw [key_quick]
  decide +kernel

end PriceKey
