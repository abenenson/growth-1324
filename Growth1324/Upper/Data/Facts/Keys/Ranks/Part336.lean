import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 110 of 128, ranks 451894 to 452993. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_110_2 : joinScan keyJoint noMark 451894 [⟨0,23⟩,⟨126,0⟩] = some 287 := by
  rw [key_quick]
  decide +kernel

theorem key_110_3 : joinScan keyJoint noMark 452204 [⟨6,98⟩] = some 566 := by
  rw [key_quick]
  decide +kernel

end PriceKey
