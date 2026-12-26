import Growth1324.Upper.Check.Keys.Production.Store.BareWords

/-! Payment starts, codes 22528 to 23039. -/
namespace PriceKey

theorem seed_44_0 : stretch (lightM seedJoint) 22528 = true := by decide +kernel

theorem seed_44_1 : stretch (lightM seedJoint) 22784 = true := by decide +kernel

theorem seed_44 : ∀ k, k < 2 → stretch (lightM seedJoint) (512*44+256*k) = true
  | 0, _ => seed_44_0
  | 1, _ => seed_44_1
  | k+2, h => absurd h (by omega)

end PriceKey
