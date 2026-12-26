module

public import Growth1324.Lower.Finite.Sites.Walks.RealStore
public import Growth1324.Lower.Data.Sites.Labels.Part013

/-! # The floor tests of all sites at the places 53248 to 57343 -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data

theorem floors13_0 : rangeOk (floorAt (read sites13)) 1024 53248 = true := by decide +kernel
theorem floors13_1 : rangeOk (floorAt (read sites13)) 1024 54272 = true := by decide +kernel
theorem floors13_2 : rangeOk (floorAt (read sites13)) 1024 55296 = true := by decide +kernel
theorem floors13_3 : rangeOk (floorAt (read sites13)) 1024 56320 = true := by decide +kernel

theorem floors13 (p : ℕ) (lo : 53248 ≤ p) (hi : p < 57344) : floorAt (read sites13) p = true := by
  rcases Nat.lt_or_ge p 54272 with h|h0
  · exact rangeOk_at floors13_0 lo (by omega)
  rcases Nat.lt_or_ge p 55296 with h|h1
  · exact rangeOk_at floors13_1 h0 (by omega)
  rcases Nat.lt_or_ge p 56320 with h|h2
  · exact rangeOk_at floors13_2 h1 (by omega)
  exact rangeOk_at floors13_3 h2 (by omega)

end Domino.Motif.Bind.Rule.Lanes.Data
