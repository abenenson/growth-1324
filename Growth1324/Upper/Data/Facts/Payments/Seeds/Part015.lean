import Growth1324.Upper.Check.Keys.Production.Store.BareWords

/-! Payment starts, codes 7680 to 8191. -/
namespace PriceKey

theorem seed_15_0 : stretch (lightM seedJoint) 7680 = true := by decide +kernel

theorem seed_15_1 : stretch (lightM seedJoint) 7936 = true := by decide +kernel

theorem seed_15 : ∀ k, k < 2 → stretch (lightM seedJoint) (512*15+256*k) = true
  | 0, _ => seed_15_0
  | 1, _ => seed_15_1
  | k+2, h => absurd h (by omega)

end PriceKey
