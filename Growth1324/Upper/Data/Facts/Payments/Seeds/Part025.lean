import Growth1324.Upper.Check.Keys.Production.Store.BareWords

/-! Payment starts, codes 12800 to 13311. -/
namespace PriceKey

theorem seed_25_0 : stretch (lightM seedJoint) 12800 = true := by decide +kernel

theorem seed_25_1 : stretch (lightM seedJoint) 13056 = true := by decide +kernel

theorem seed_25 : ∀ k, k < 2 → stretch (lightM seedJoint) (512*25+256*k) = true
  | 0, _ => seed_25_0
  | 1, _ => seed_25_1
  | k+2, h => absurd h (by omega)

end PriceKey
