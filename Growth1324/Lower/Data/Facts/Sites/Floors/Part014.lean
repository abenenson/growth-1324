module

public import Growth1324.Lower.Finite.Sites.Walks.RealStore
public import Growth1324.Lower.Data.Sites.Labels.Part014

/-! # The floor tests of all sites at the places 57344 to 59999 -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data

theorem floors14_0 : rangeOk (floorAt (read sites14)) 1024 57344 = true := by decide +kernel
theorem floors14_1 : rangeOk (floorAt (read sites14)) 1024 58368 = true := by decide +kernel
theorem floors14_2 : rangeOk (floorAt (read sites14)) 608 59392 = true := by decide +kernel

theorem floors14 (p : ℕ) (lo : 57344 ≤ p) (hi : p < 60000) : floorAt (read sites14) p = true := by
  rcases Nat.lt_or_ge p 58368 with h|h0
  · exact rangeOk_at floors14_0 lo (by omega)
  rcases Nat.lt_or_ge p 59392 with h|h1
  · exact rangeOk_at floors14_1 h0 (by omega)
  exact rangeOk_at floors14_2 h1 (by omega)

end Domino.Motif.Bind.Rule.Lanes.Data
