import Growth1324.Upper.Check.Keys.Production.Store.BareWords

/-! Payment starts, codes 23040 to 23551. -/
namespace PriceKey

theorem seed_45_0 : stretch (lightM seedJoint) 23040 = true := by decide +kernel

theorem seed_45_1 : stretch (lightM seedJoint) 23296 = true := by decide +kernel

theorem seed_45 : ∀ k, k < 2 → stretch (lightM seedJoint) (512*45+256*k) = true
  | 0, _ => seed_45_0
  | 1, _ => seed_45_1
  | k+2, h => absurd h (by omega)

end PriceKey
