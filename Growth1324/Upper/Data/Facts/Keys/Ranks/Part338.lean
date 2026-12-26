import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 111 of 128, ranks 454618 to 455088. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_111_0 : joinScan keyJoint noMark 454618 [⟨0,13⟩,⟨173,0⟩] = some 264 := by
  rw [key_quick]
  decide +kernel

theorem key_111_1 : joinScan keyJoint noMark 454895 [⟨194,0⟩] = some 194 := by
  rw [key_quick]
  decide +kernel

end PriceKey
