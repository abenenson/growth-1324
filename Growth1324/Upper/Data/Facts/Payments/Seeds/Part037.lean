import Growth1324.Upper.Check.Keys.Production.Store.BareWords

/-! Payment starts, codes 18944 to 19455. -/
namespace PriceKey

theorem seed_37_0 : stretch (lightM seedJoint) 18944 = true := by decide +kernel

theorem seed_37_1 : stretch (lightM seedJoint) 19200 = true := by decide +kernel

theorem seed_37 : ∀ k, k < 2 → stretch (lightM seedJoint) (512*37+256*k) = true
  | 0, _ => seed_37_0
  | 1, _ => seed_37_1
  | k+2, h => absurd h (by omega)

end PriceKey
