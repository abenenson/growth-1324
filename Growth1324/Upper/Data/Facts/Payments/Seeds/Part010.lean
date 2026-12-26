import Growth1324.Upper.Check.Keys.Production.Store.BareWords

/-! Payment starts, codes 5120 to 5631. -/
namespace PriceKey

theorem seed_10_0 : stretch (lightM seedJoint) 5120 = true := by decide +kernel

theorem seed_10_1 : stretch (lightM seedJoint) 5376 = true := by decide +kernel

theorem seed_10 : ∀ k, k < 2 → stretch (lightM seedJoint) (512*10+256*k) = true
  | 0, _ => seed_10_0
  | 1, _ => seed_10_1
  | k+2, h => absurd h (by omega)

end PriceKey
