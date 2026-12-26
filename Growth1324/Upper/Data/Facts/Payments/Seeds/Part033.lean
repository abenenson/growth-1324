import Growth1324.Upper.Check.Keys.Production.Store.BareWords

/-! Payment starts, codes 16896 to 17407. -/
namespace PriceKey

theorem seed_33_0 : stretch (lightM seedJoint) 16896 = true := by decide +kernel

theorem seed_33_1 : stretch (lightM seedJoint) 17152 = true := by decide +kernel

theorem seed_33 : ∀ k, k < 2 → stretch (lightM seedJoint) (512*33+256*k) = true
  | 0, _ => seed_33_0
  | 1, _ => seed_33_1
  | k+2, h => absurd h (by omega)

end PriceKey
