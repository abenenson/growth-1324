import Growth1324.Upper.Check.Keys.Production.Store.BareWords

/-! Payment starts, codes 17408 to 17919. -/
namespace PriceKey

theorem seed_34_0 : stretch (lightM seedJoint) 17408 = true := by decide +kernel

theorem seed_34_1 : stretch (lightM seedJoint) 17664 = true := by decide +kernel

theorem seed_34 : ∀ k, k < 2 → stretch (lightM seedJoint) (512*34+256*k) = true
  | 0, _ => seed_34_0
  | 1, _ => seed_34_1
  | k+2, h => absurd h (by omega)

end PriceKey
