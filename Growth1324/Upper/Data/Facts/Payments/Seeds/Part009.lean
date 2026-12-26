import Growth1324.Upper.Check.Keys.Production.Store.BareWords

/-! Payment starts, codes 4608 to 5119. -/
namespace PriceKey

theorem seed_09_0 : stretch (lightM seedJoint) 4608 = true := by decide +kernel

theorem seed_09_1 : stretch (lightM seedJoint) 4864 = true := by decide +kernel

theorem seed_09 : ∀ k, k < 2 → stretch (lightM seedJoint) (512*9+256*k) = true
  | 0, _ => seed_09_0
  | 1, _ => seed_09_1
  | k+2, h => absurd h (by omega)

end PriceKey
