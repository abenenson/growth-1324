import Growth1324.Upper.Check.Keys.Production.Store.BareWords

/-! Payment starts, codes 17920 to 18431. -/
namespace PriceKey

theorem seed_35_0 : stretch (lightM seedJoint) 17920 = true := by decide +kernel

theorem seed_35_1 : stretch (lightM seedJoint) 18176 = true := by decide +kernel

theorem seed_35 : ∀ k, k < 2 → stretch (lightM seedJoint) (512*35+256*k) = true
  | 0, _ => seed_35_0
  | 1, _ => seed_35_1
  | k+2, h => absurd h (by omega)

end PriceKey
