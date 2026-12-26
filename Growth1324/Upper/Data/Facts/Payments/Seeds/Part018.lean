import Growth1324.Upper.Check.Keys.Production.Store.BareWords

/-! Payment starts, codes 9216 to 9727. -/
namespace PriceKey

theorem seed_18_0 : stretch (lightM seedJoint) 9216 = true := by decide +kernel

theorem seed_18_1 : stretch (lightM seedJoint) 9472 = true := by decide +kernel

theorem seed_18 : ∀ k, k < 2 → stretch (lightM seedJoint) (512*18+256*k) = true
  | 0, _ => seed_18_0
  | 1, _ => seed_18_1
  | k+2, h => absurd h (by omega)

end PriceKey
