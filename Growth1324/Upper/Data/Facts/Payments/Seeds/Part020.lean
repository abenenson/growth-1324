import Growth1324.Upper.Check.Keys.Production.Store.BareWords

/-! Payment starts, codes 10240 to 10751. -/
namespace PriceKey

theorem seed_20_0 : stretch (lightM seedJoint) 10240 = true := by decide +kernel

theorem seed_20_1 : stretch (lightM seedJoint) 10496 = true := by decide +kernel

theorem seed_20 : ∀ k, k < 2 → stretch (lightM seedJoint) (512*20+256*k) = true
  | 0, _ => seed_20_0
  | 1, _ => seed_20_1
  | k+2, h => absurd h (by omega)

end PriceKey
