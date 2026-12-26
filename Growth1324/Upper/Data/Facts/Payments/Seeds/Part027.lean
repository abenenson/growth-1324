import Growth1324.Upper.Check.Keys.Production.Store.BareWords

/-! Payment starts, codes 13824 to 14335. -/
namespace PriceKey

theorem seed_27_0 : stretch (lightM seedJoint) 13824 = true := by decide +kernel

theorem seed_27_1 : stretch (lightM seedJoint) 14080 = true := by decide +kernel

theorem seed_27 : ∀ k, k < 2 → stretch (lightM seedJoint) (512*27+256*k) = true
  | 0, _ => seed_27_0
  | 1, _ => seed_27_1
  | k+2, h => absurd h (by omega)

end PriceKey
