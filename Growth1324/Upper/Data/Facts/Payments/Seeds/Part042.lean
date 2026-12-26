import Growth1324.Upper.Check.Keys.Production.Store.BareWords

/-! Payment starts, codes 21504 to 22015. -/
namespace PriceKey

theorem seed_42_0 : stretch (lightM seedJoint) 21504 = true := by decide +kernel

theorem seed_42_1 : stretch (lightM seedJoint) 21760 = true := by decide +kernel

theorem seed_42 : ∀ k, k < 2 → stretch (lightM seedJoint) (512*42+256*k) = true
  | 0, _ => seed_42_0
  | 1, _ => seed_42_1
  | k+2, h => absurd h (by omega)

end PriceKey
