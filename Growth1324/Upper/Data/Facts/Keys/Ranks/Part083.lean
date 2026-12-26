import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 27 of 128, ranks 110575 to 112108. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_027_0 : joinScan keyJoint noMark 110575 [⟨0,153⟩] = some 1071 := by
  rw [key_quick]
  decide +kernel

theorem key_027_1 : joinScan keyJoint noMark 111799 [⟨0,10⟩,⟨230,0⟩] = some 300 := by
  rw [key_quick]
  decide +kernel

end PriceKey
