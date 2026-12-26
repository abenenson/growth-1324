import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 10 of 128, ranks 40949 to 42316. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_010_0 : joinScan keyJoint noMark 40949 [⟨0,85⟩] = some 420 := by
  rw [key_quick]
  decide +kernel

theorem key_010_1 : joinScan keyJoint noMark 41629 [⟨0,86⟩] = some 483 := by
  rw [key_quick]
  decide +kernel

end PriceKey
