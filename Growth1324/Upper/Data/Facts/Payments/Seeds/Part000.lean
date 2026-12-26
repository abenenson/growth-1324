import Growth1324.Upper.Check.Keys.Production.Store.BareWords

/-! Payment starts, codes 0 to 511. -/
namespace PriceKey

theorem seed_00_0 : stretch (lightM seedJoint) 0 = true := by decide +kernel

theorem seed_00_1 : stretch (lightM seedJoint) 256 = true := by decide +kernel

theorem seed_00 : ∀ k, k < 2 → stretch (lightM seedJoint) (512*0+256*k) = true
  | 0, _ => seed_00_0
  | 1, _ => seed_00_1
  | k+2, h => absurd h (by omega)

end PriceKey
