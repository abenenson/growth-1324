import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 116 of 128, ranks 476455 to 477554. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_116_2 : joinScan keyJoint noMark 476455 [⟨0,62⟩,⟨63,0⟩] = some 469 := by
  rw [key_quick]
  decide +kernel

theorem key_116_3 : joinScan keyJoint noMark 477014 [⟨69,59⟩] = some 391 := by
  rw [key_quick]
  decide +kernel

end PriceKey
