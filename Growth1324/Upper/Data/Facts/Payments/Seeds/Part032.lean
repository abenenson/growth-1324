import Growth1324.Upper.Check.Keys.Production.Store.BareWords

/-! Payment starts, codes 16384 to 16895. -/
namespace PriceKey

theorem seed_32_0 : stretch (lightM seedJoint) 16384 = true := by decide +kernel

theorem seed_32_1 : stretch (lightM seedJoint) 16640 = true := by decide +kernel

theorem seed_32 : ∀ k, k < 2 → stretch (lightM seedJoint) (512*32+256*k) = true
  | 0, _ => seed_32_0
  | 1, _ => seed_32_1
  | k+2, h => absurd h (by omega)

end PriceKey
