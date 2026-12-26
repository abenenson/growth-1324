import Growth1324.Upper.Check.Keys.Production.Store.BareWords

/-! Payment starts, codes 3584 to 4095. -/
namespace PriceKey

theorem seed_07_0 : stretch (lightM seedJoint) 3584 = true := by decide +kernel

theorem seed_07_1 : stretch (lightM seedJoint) 3840 = true := by decide +kernel

theorem seed_07 : ∀ k, k < 2 → stretch (lightM seedJoint) (512*7+256*k) = true
  | 0, _ => seed_07_0
  | 1, _ => seed_07_1
  | k+2, h => absurd h (by omega)

end PriceKey
