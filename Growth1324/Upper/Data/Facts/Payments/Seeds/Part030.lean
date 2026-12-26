import Growth1324.Upper.Check.Keys.Production.Store.BareWords

/-! Payment starts, codes 15360 to 15871. -/
namespace PriceKey

theorem seed_30_0 : stretch (lightM seedJoint) 15360 = true := by decide +kernel

theorem seed_30_1 : stretch (lightM seedJoint) 15616 = true := by decide +kernel

theorem seed_30 : ∀ k, k < 2 → stretch (lightM seedJoint) (512*30+256*k) = true
  | 0, _ => seed_30_0
  | 1, _ => seed_30_1
  | k+2, h => absurd h (by omega)

end PriceKey
