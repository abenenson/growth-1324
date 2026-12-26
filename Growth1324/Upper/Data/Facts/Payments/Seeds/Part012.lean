import Growth1324.Upper.Check.Keys.Production.Store.BareWords

/-! Payment starts, codes 6144 to 6655. -/
namespace PriceKey

theorem seed_12_0 : stretch (lightM seedJoint) 6144 = true := by decide +kernel

theorem seed_12_1 : stretch (lightM seedJoint) 6400 = true := by decide +kernel

theorem seed_12 : ∀ k, k < 2 → stretch (lightM seedJoint) (512*12+256*k) = true
  | 0, _ => seed_12_0
  | 1, _ => seed_12_1
  | k+2, h => absurd h (by omega)

end PriceKey
