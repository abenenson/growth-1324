import Growth1324.Upper.Check.Keys.Production.Store.BareWords

/-! Payment starts, codes 19456 to 19967. -/
namespace PriceKey

theorem seed_38_0 : stretch (lightM seedJoint) 19456 = true := by decide +kernel

theorem seed_38_1 : stretch (lightM seedJoint) 19712 = true := by decide +kernel

theorem seed_38 : ∀ k, k < 2 → stretch (lightM seedJoint) (512*38+256*k) = true
  | 0, _ => seed_38_0
  | 1, _ => seed_38_1
  | k+2, h => absurd h (by omega)

end PriceKey
