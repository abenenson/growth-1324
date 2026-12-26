import Growth1324.Upper.Check.Keys.Production.Store.BareWords

/-! Payment starts, codes 12288 to 12799. -/
namespace PriceKey

theorem seed_24_0 : stretch (lightM seedJoint) 12288 = true := by decide +kernel

theorem seed_24_1 : stretch (lightM seedJoint) 12544 = true := by decide +kernel

theorem seed_24 : ∀ k, k < 2 → stretch (lightM seedJoint) (512*24+256*k) = true
  | 0, _ => seed_24_0
  | 1, _ => seed_24_1
  | k+2, h => absurd h (by omega)

end PriceKey
