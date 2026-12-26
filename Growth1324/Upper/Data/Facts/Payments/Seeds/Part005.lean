import Growth1324.Upper.Check.Keys.Production.Store.BareWords

/-! Payment starts, codes 2560 to 3071. -/
namespace PriceKey

theorem seed_05_0 : stretch (lightM seedJoint) 2560 = true := by decide +kernel

theorem seed_05_1 : stretch (lightM seedJoint) 2816 = true := by decide +kernel

theorem seed_05 : ∀ k, k < 2 → stretch (lightM seedJoint) (512*5+256*k) = true
  | 0, _ => seed_05_0
  | 1, _ => seed_05_1
  | k+2, h => absurd h (by omega)

end PriceKey
