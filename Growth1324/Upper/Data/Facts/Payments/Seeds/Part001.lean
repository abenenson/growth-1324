import Growth1324.Upper.Check.Keys.Production.Store.BareWords

/-! Payment starts, codes 512 to 1023. -/
namespace PriceKey

theorem seed_01_0 : stretch (lightM seedJoint) 512 = true := by decide +kernel

theorem seed_01_1 : stretch (lightM seedJoint) 768 = true := by decide +kernel

theorem seed_01 : ∀ k, k < 2 → stretch (lightM seedJoint) (512*1+256*k) = true
  | 0, _ => seed_01_0
  | 1, _ => seed_01_1
  | k+2, h => absurd h (by omega)

end PriceKey
