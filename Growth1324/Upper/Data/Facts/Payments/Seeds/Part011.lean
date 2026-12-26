import Growth1324.Upper.Check.Keys.Production.Store.BareWords

/-! Payment starts, codes 5632 to 6143. -/
namespace PriceKey

theorem seed_11_0 : stretch (lightM seedJoint) 5632 = true := by decide +kernel

theorem seed_11_1 : stretch (lightM seedJoint) 5888 = true := by decide +kernel

theorem seed_11 : ∀ k, k < 2 → stretch (lightM seedJoint) (512*11+256*k) = true
  | 0, _ => seed_11_0
  | 1, _ => seed_11_1
  | k+2, h => absurd h (by omega)

end PriceKey
