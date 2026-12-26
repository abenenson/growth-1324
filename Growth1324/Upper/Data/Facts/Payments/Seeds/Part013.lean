import Growth1324.Upper.Check.Keys.Production.Store.BareWords

/-! Payment starts, codes 6656 to 7167. -/
namespace PriceKey

theorem seed_13_0 : stretch (lightM seedJoint) 6656 = true := by decide +kernel

theorem seed_13_1 : stretch (lightM seedJoint) 6912 = true := by decide +kernel

theorem seed_13 : ∀ k, k < 2 → stretch (lightM seedJoint) (512*13+256*k) = true
  | 0, _ => seed_13_0
  | 1, _ => seed_13_1
  | k+2, h => absurd h (by omega)

end PriceKey
