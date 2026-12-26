module

public import Growth1324.Lower.Finite.Sites.Walks.RealStore
public import Growth1324.Lower.Data.Sites.Labels.Part010

/-! # The floor tests of all sites at the places 40960 to 45055 -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data

theorem floors10_0 : rangeOk (floorAt (read sites10)) 1024 40960 = true := by decide +kernel
theorem floors10_1 : rangeOk (floorAt (read sites10)) 1024 41984 = true := by decide +kernel
theorem floors10_2 : rangeOk (floorAt (read sites10)) 1024 43008 = true := by decide +kernel
theorem floors10_3 : rangeOk (floorAt (read sites10)) 1024 44032 = true := by decide +kernel

theorem floors10 (p : ℕ) (lo : 40960 ≤ p) (hi : p < 45056) : floorAt (read sites10) p = true := by
  rcases Nat.lt_or_ge p 41984 with h|h0
  · exact rangeOk_at floors10_0 lo (by omega)
  rcases Nat.lt_or_ge p 43008 with h|h1
  · exact rangeOk_at floors10_1 h0 (by omega)
  rcases Nat.lt_or_ge p 44032 with h|h2
  · exact rangeOk_at floors10_2 h1 (by omega)
  exact rangeOk_at floors10_3 h2 (by omega)

end Domino.Motif.Bind.Rule.Lanes.Data
