import Growth1324.Upper.Check.Keys.Production.Store.BareWords

/-! Payment starts, codes 11776 to 12287. -/
namespace PriceKey

theorem seed_23_0 : stretch (lightM seedJoint) 11776 = true := by decide +kernel

theorem seed_23_1 : stretch (lightM seedJoint) 12032 = true := by decide +kernel

theorem seed_23 : ∀ k, k < 2 → stretch (lightM seedJoint) (512*23+256*k) = true
  | 0, _ => seed_23_0
  | 1, _ => seed_23_1
  | k+2, h => absurd h (by omega)

end PriceKey
