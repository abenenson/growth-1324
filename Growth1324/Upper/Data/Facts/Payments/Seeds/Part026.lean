import Growth1324.Upper.Check.Keys.Production.Store.BareWords

/-! Payment starts, codes 13312 to 13823. -/
namespace PriceKey

theorem seed_26_0 : stretch (lightM seedJoint) 13312 = true := by decide +kernel

theorem seed_26_1 : stretch (lightM seedJoint) 13568 = true := by decide +kernel

theorem seed_26 : ∀ k, k < 2 → stretch (lightM seedJoint) (512*26+256*k) = true
  | 0, _ => seed_26_0
  | 1, _ => seed_26_1
  | k+2, h => absurd h (by omega)

end PriceKey
