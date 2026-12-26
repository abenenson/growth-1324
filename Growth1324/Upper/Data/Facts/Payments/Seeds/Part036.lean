import Growth1324.Upper.Check.Keys.Production.Store.BareWords

/-! Payment starts, codes 18432 to 18943. -/
namespace PriceKey

theorem seed_36_0 : stretch (lightM seedJoint) 18432 = true := by decide +kernel

theorem seed_36_1 : stretch (lightM seedJoint) 18688 = true := by decide +kernel

theorem seed_36 : ∀ k, k < 2 → stretch (lightM seedJoint) (512*36+256*k) = true
  | 0, _ => seed_36_0
  | 1, _ => seed_36_1
  | k+2, h => absurd h (by omega)

end PriceKey
