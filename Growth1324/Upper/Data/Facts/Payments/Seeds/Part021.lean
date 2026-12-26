import Growth1324.Upper.Check.Keys.Production.Store.BareWords

/-! Payment starts, codes 10752 to 11263. -/
namespace PriceKey

theorem seed_21_0 : stretch (lightM seedJoint) 10752 = true := by decide +kernel

theorem seed_21_1 : stretch (lightM seedJoint) 11008 = true := by decide +kernel

theorem seed_21 : ∀ k, k < 2 → stretch (lightM seedJoint) (512*21+256*k) = true
  | 0, _ => seed_21_0
  | 1, _ => seed_21_1
  | k+2, h => absurd h (by omega)

end PriceKey
