import Growth1324.Upper.Check.Keys.Production.Store.BareWords

/-! Payment starts, codes 8192 to 8703. -/
namespace PriceKey

theorem seed_16_0 : stretch (lightM seedJoint) 8192 = true := by decide +kernel

theorem seed_16_1 : stretch (lightM seedJoint) 8448 = true := by decide +kernel

theorem seed_16 : ∀ k, k < 2 → stretch (lightM seedJoint) (512*16+256*k) = true
  | 0, _ => seed_16_0
  | 1, _ => seed_16_1
  | k+2, h => absurd h (by omega)

end PriceKey
