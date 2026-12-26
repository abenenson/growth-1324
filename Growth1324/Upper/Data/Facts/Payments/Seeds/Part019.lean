import Growth1324.Upper.Check.Keys.Production.Store.BareWords

/-! Payment starts, codes 9728 to 10239. -/
namespace PriceKey

theorem seed_19_0 : stretch (lightM seedJoint) 9728 = true := by decide +kernel

theorem seed_19_1 : stretch (lightM seedJoint) 9984 = true := by decide +kernel

theorem seed_19 : ∀ k, k < 2 → stretch (lightM seedJoint) (512*19+256*k) = true
  | 0, _ => seed_19_0
  | 1, _ => seed_19_1
  | k+2, h => absurd h (by omega)

end PriceKey
