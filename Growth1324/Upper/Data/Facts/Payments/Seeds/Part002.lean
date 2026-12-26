import Growth1324.Upper.Check.Keys.Production.Store.BareWords

/-! Payment starts, codes 1024 to 1535. -/
namespace PriceKey

theorem seed_02_0 : stretch (lightM seedJoint) 1024 = true := by decide +kernel

theorem seed_02_1 : stretch (lightM seedJoint) 1280 = true := by decide +kernel

theorem seed_02 : ∀ k, k < 2 → stretch (lightM seedJoint) (512*2+256*k) = true
  | 0, _ => seed_02_0
  | 1, _ => seed_02_1
  | k+2, h => absurd h (by omega)

end PriceKey
