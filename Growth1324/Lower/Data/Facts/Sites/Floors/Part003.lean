module

public import Growth1324.Lower.Finite.Sites.Walks.RealStore
public import Growth1324.Lower.Data.Sites.Labels.Part003

/-! # The floor tests of all sites at the places 12288 to 16383 -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data

theorem floors3_0 : rangeOk (floorAt (read sites3)) 1024 12288 = true := by decide +kernel
theorem floors3_1 : rangeOk (floorAt (read sites3)) 1024 13312 = true := by decide +kernel
theorem floors3_2 : rangeOk (floorAt (read sites3)) 1024 14336 = true := by decide +kernel
theorem floors3_3 : rangeOk (floorAt (read sites3)) 1024 15360 = true := by decide +kernel

theorem floors3 (p : ℕ) (lo : 12288 ≤ p) (hi : p < 16384) : floorAt (read sites3) p = true := by
  rcases Nat.lt_or_ge p 13312 with h|h0
  · exact rangeOk_at floors3_0 lo (by omega)
  rcases Nat.lt_or_ge p 14336 with h|h1
  · exact rangeOk_at floors3_1 h0 (by omega)
  rcases Nat.lt_or_ge p 15360 with h|h2
  · exact rangeOk_at floors3_2 h1 (by omega)
  exact rangeOk_at floors3_3 h2 (by omega)

end Domino.Motif.Bind.Rule.Lanes.Data
