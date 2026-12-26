import Growth1324.Upper.Check.Keys.Production.Store.BareWords

/-! Payment starts, codes 14336 to 14847. -/
namespace PriceKey

theorem seed_28_0 : stretch (lightM seedJoint) 14336 = true := by decide +kernel

theorem seed_28_1 : stretch (lightM seedJoint) 14592 = true := by decide +kernel

theorem seed_28 : ∀ k, k < 2 → stretch (lightM seedJoint) (512*28+256*k) = true
  | 0, _ => seed_28_0
  | 1, _ => seed_28_1
  | k+2, h => absurd h (by omega)

end PriceKey
