module

public import Growth1324.Lower.Finite.Sites.Walks.RealStore
public import Growth1324.Lower.Data.Sites.Labels.Part006

/-! # The floor tests of all sites at the places 24576 to 28671 -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data

theorem floors6_0 : rangeOk (floorAt (read sites6)) 1024 24576 = true := by decide +kernel
theorem floors6_1 : rangeOk (floorAt (read sites6)) 1024 25600 = true := by decide +kernel
theorem floors6_2 : rangeOk (floorAt (read sites6)) 1024 26624 = true := by decide +kernel
theorem floors6_3 : rangeOk (floorAt (read sites6)) 1024 27648 = true := by decide +kernel

theorem floors6 (p : ℕ) (lo : 24576 ≤ p) (hi : p < 28672) : floorAt (read sites6) p = true := by
  rcases Nat.lt_or_ge p 25600 with h|h0
  · exact rangeOk_at floors6_0 lo (by omega)
  rcases Nat.lt_or_ge p 26624 with h|h1
  · exact rangeOk_at floors6_1 h0 (by omega)
  rcases Nat.lt_or_ge p 27648 with h|h2
  · exact rangeOk_at floors6_2 h1 (by omega)
  exact rangeOk_at floors6_3 h2 (by omega)

end Domino.Motif.Bind.Rule.Lanes.Data
