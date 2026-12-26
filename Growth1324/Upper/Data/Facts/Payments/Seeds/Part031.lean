import Growth1324.Upper.Check.Keys.Production.Store.BareWords

/-! Payment starts, codes 15872 to 16383. -/
namespace PriceKey

theorem seed_31_0 : stretch (lightM seedJoint) 15872 = true := by decide +kernel

theorem seed_31_1 : stretch (lightM seedJoint) 16128 = true := by decide +kernel

theorem seed_31 : ∀ k, k < 2 → stretch (lightM seedJoint) (512*31+256*k) = true
  | 0, _ => seed_31_0
  | 1, _ => seed_31_1
  | k+2, h => absurd h (by omega)

end PriceKey
