import Growth1324.Upper.Check.Keys.Production.Store.BareWords

/-! Payment starts, codes 20992 to 21503. -/
namespace PriceKey

theorem seed_41_0 : stretch (lightM seedJoint) 20992 = true := by decide +kernel

theorem seed_41_1 : stretch (lightM seedJoint) 21248 = true := by decide +kernel

theorem seed_41 : ∀ k, k < 2 → stretch (lightM seedJoint) (512*41+256*k) = true
  | 0, _ => seed_41_0
  | 1, _ => seed_41_1
  | k+2, h => absurd h (by omega)

end PriceKey
