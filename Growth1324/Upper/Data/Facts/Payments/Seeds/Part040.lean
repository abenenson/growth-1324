import Growth1324.Upper.Check.Keys.Production.Store.BareWords

/-! Payment starts, codes 20480 to 20991. -/
namespace PriceKey

theorem seed_40_0 : stretch (lightM seedJoint) 20480 = true := by decide +kernel

theorem seed_40_1 : stretch (lightM seedJoint) 20736 = true := by decide +kernel

theorem seed_40 : ∀ k, k < 2 → stretch (lightM seedJoint) (512*40+256*k) = true
  | 0, _ => seed_40_0
  | 1, _ => seed_40_1
  | k+2, h => absurd h (by omega)

end PriceKey
