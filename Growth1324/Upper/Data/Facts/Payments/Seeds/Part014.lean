import Growth1324.Upper.Check.Keys.Production.Store.BareWords

/-! Payment starts, codes 7168 to 7679. -/
namespace PriceKey

theorem seed_14_0 : stretch (lightM seedJoint) 7168 = true := by decide +kernel

theorem seed_14_1 : stretch (lightM seedJoint) 7424 = true := by decide +kernel

theorem seed_14 : ∀ k, k < 2 → stretch (lightM seedJoint) (512*14+256*k) = true
  | 0, _ => seed_14_0
  | 1, _ => seed_14_1
  | k+2, h => absurd h (by omega)

end PriceKey
