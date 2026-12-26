import Growth1324.Upper.Check.Keys.Production.Store.BareWords

/-! Payment starts, codes 19968 to 20479. -/
namespace PriceKey

theorem seed_39_0 : stretch (lightM seedJoint) 19968 = true := by decide +kernel

theorem seed_39_1 : stretch (lightM seedJoint) 20224 = true := by decide +kernel

theorem seed_39 : ∀ k, k < 2 → stretch (lightM seedJoint) (512*39+256*k) = true
  | 0, _ => seed_39_0
  | 1, _ => seed_39_1
  | k+2, h => absurd h (by omega)

end PriceKey
