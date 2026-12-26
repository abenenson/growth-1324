module

public import Growth1324.Lower.Finite.Sites.Walks.RealStore
public import Growth1324.Lower.Data.Sites.Labels.Part008

/-! # The floor tests of all sites at the places 32768 to 36863 -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data

theorem floors8_0 : rangeOk (floorAt (read sites8)) 1024 32768 = true := by decide +kernel
theorem floors8_1 : rangeOk (floorAt (read sites8)) 1024 33792 = true := by decide +kernel
theorem floors8_2 : rangeOk (floorAt (read sites8)) 1024 34816 = true := by decide +kernel
theorem floors8_3 : rangeOk (floorAt (read sites8)) 1024 35840 = true := by decide +kernel

theorem floors8 (p : ℕ) (lo : 32768 ≤ p) (hi : p < 36864) : floorAt (read sites8) p = true := by
  rcases Nat.lt_or_ge p 33792 with h|h0
  · exact rangeOk_at floors8_0 lo (by omega)
  rcases Nat.lt_or_ge p 34816 with h|h1
  · exact rangeOk_at floors8_1 h0 (by omega)
  rcases Nat.lt_or_ge p 35840 with h|h2
  · exact rangeOk_at floors8_2 h1 (by omega)
  exact rangeOk_at floors8_3 h2 (by omega)

end Domino.Motif.Bind.Rule.Lanes.Data
