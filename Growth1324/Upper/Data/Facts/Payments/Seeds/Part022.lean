import Growth1324.Upper.Check.Keys.Production.Store.BareWords

/-! Payment starts, codes 11264 to 11775. -/
namespace PriceKey

theorem seed_22_0 : stretch (lightM seedJoint) 11264 = true := by decide +kernel

theorem seed_22_1 : stretch (lightM seedJoint) 11520 = true := by decide +kernel

theorem seed_22 : ∀ k, k < 2 → stretch (lightM seedJoint) (512*22+256*k) = true
  | 0, _ => seed_22_0
  | 1, _ => seed_22_1
  | k+2, h => absurd h (by omega)

end PriceKey
