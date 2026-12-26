import Growth1324.Upper.Check.Keys.Production.Store.BareWords

/-! Payment starts, codes 22016 to 22527. -/
namespace PriceKey

theorem seed_43_0 : stretch (lightM seedJoint) 22016 = true := by decide +kernel

theorem seed_43_1 : stretch (lightM seedJoint) 22272 = true := by decide +kernel

theorem seed_43 : ∀ k, k < 2 → stretch (lightM seedJoint) (512*43+256*k) = true
  | 0, _ => seed_43_0
  | 1, _ => seed_43_1
  | k+2, h => absurd h (by omega)

end PriceKey
