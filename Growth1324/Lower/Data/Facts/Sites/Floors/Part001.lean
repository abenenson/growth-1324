module

public import Growth1324.Lower.Finite.Sites.Walks.RealStore
public import Growth1324.Lower.Data.Sites.Labels.Part001

/-! # The floor tests of all sites at the places 4096 to 8191 -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data

theorem floors1_0 : rangeOk (floorAt (read sites1)) 1024 4096 = true := by decide +kernel
theorem floors1_1 : rangeOk (floorAt (read sites1)) 1024 5120 = true := by decide +kernel
theorem floors1_2 : rangeOk (floorAt (read sites1)) 1024 6144 = true := by decide +kernel
theorem floors1_3 : rangeOk (floorAt (read sites1)) 1024 7168 = true := by decide +kernel

theorem floors1 (p : ℕ) (lo : 4096 ≤ p) (hi : p < 8192) : floorAt (read sites1) p = true := by
  rcases Nat.lt_or_ge p 5120 with h|h0
  · exact rangeOk_at floors1_0 lo (by omega)
  rcases Nat.lt_or_ge p 6144 with h|h1
  · exact rangeOk_at floors1_1 h0 (by omega)
  rcases Nat.lt_or_ge p 7168 with h|h2
  · exact rangeOk_at floors1_2 h1 (by omega)
  exact rangeOk_at floors1_3 h2 (by omega)

end Domino.Motif.Bind.Rule.Lanes.Data
