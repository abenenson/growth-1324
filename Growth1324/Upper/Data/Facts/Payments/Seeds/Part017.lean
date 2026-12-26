import Growth1324.Upper.Check.Keys.Production.Store.BareWords

/-! Payment starts, codes 8704 to 9215. -/
namespace PriceKey

theorem seed_17_0 : stretch (lightM seedJoint) 8704 = true := by decide +kernel

theorem seed_17_1 : stretch (lightM seedJoint) 8960 = true := by decide +kernel

theorem seed_17 : ∀ k, k < 2 → stretch (lightM seedJoint) (512*17+256*k) = true
  | 0, _ => seed_17_0
  | 1, _ => seed_17_1
  | k+2, h => absurd h (by omega)

end PriceKey
