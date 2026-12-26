import Growth1324.Upper.Check.Keys.Production.Store.BareWords

/-! Payment starts, codes 14848 to 15359. -/
namespace PriceKey

theorem seed_29_0 : stretch (lightM seedJoint) 14848 = true := by decide +kernel

theorem seed_29_1 : stretch (lightM seedJoint) 15104 = true := by decide +kernel

theorem seed_29 : ∀ k, k < 2 → stretch (lightM seedJoint) (512*29+256*k) = true
  | 0, _ => seed_29_0
  | 1, _ => seed_29_1
  | k+2, h => absurd h (by omega)

end PriceKey
