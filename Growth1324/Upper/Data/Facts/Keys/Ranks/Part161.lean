import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 52 of 128, ranks 214339 to 215698. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_052_2 : joinScan keyJoint noMark 214339 [⟨0,85⟩] = some 420 := by
  rw [key_quick]
  decide +kernel

theorem key_052_3 : joinScan keyJoint noMark 215019 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

end PriceKey
