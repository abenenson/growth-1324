import Growth1324.Upper.Check.Keys.Production.Store.BareWords

/-! Payment starts, codes 2048 to 2559. -/
namespace PriceKey

theorem seed_04_0 : stretch (lightM seedJoint) 2048 = true := by decide +kernel

theorem seed_04_1 : stretch (lightM seedJoint) 2304 = true := by decide +kernel

theorem seed_04 : ∀ k, k < 2 → stretch (lightM seedJoint) (512*4+256*k) = true
  | 0, _ => seed_04_0
  | 1, _ => seed_04_1
  | k+2, h => absurd h (by omega)

end PriceKey
