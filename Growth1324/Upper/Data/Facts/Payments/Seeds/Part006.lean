import Growth1324.Upper.Check.Keys.Production.Store.BareWords

/-! Payment starts, codes 3072 to 3583. -/
namespace PriceKey

theorem seed_06_0 : stretch (lightM seedJoint) 3072 = true := by decide +kernel

theorem seed_06_1 : stretch (lightM seedJoint) 3328 = true := by decide +kernel

theorem seed_06 : ∀ k, k < 2 → stretch (lightM seedJoint) (512*6+256*k) = true
  | 0, _ => seed_06_0
  | 1, _ => seed_06_1
  | k+2, h => absurd h (by omega)

end PriceKey
