import Growth1324.Upper.Check.Keys.Production.Store.BareWords

/-! Payment starts, codes 1536 to 2047. -/
namespace PriceKey

theorem seed_03_0 : stretch (lightM seedJoint) 1536 = true := by decide +kernel

theorem seed_03_1 : stretch (lightM seedJoint) 1792 = true := by decide +kernel

theorem seed_03 : ∀ k, k < 2 → stretch (lightM seedJoint) (512*3+256*k) = true
  | 0, _ => seed_03_0
  | 1, _ => seed_03_1
  | k+2, h => absurd h (by omega)

end PriceKey
