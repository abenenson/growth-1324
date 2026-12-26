import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 5 of 128, ranks 20471 to 22466. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_005_0 : joinScan keyJoint noMark 20471 [⟨0,164⟩] = some 1148 := by
  rw [key_quick]
  decide +kernel

theorem key_005_1 : joinScan keyJoint noMark 21783 [⟨0,66⟩,⟨156,0⟩] = some 618 := by
  rw [key_quick]
  decide +kernel

end PriceKey
