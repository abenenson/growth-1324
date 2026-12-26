module

public import Growth1324.Lower.Finite.Sites.Walks.RealStore
public import Growth1324.Lower.Data.Sites.Labels.Part009

/-! # The floor tests of all sites at the places 36864 to 40959 -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data

theorem floors9_0 : rangeOk (floorAt (read sites9)) 1024 36864 = true := by decide +kernel
theorem floors9_1 : rangeOk (floorAt (read sites9)) 1024 37888 = true := by decide +kernel
theorem floors9_2 : rangeOk (floorAt (read sites9)) 1024 38912 = true := by decide +kernel
theorem floors9_3 : rangeOk (floorAt (read sites9)) 1024 39936 = true := by decide +kernel

theorem floors9 (p : ℕ) (lo : 36864 ≤ p) (hi : p < 40960) : floorAt (read sites9) p = true := by
  rcases Nat.lt_or_ge p 37888 with h|h0
  · exact rangeOk_at floors9_0 lo (by omega)
  rcases Nat.lt_or_ge p 38912 with h|h1
  · exact rangeOk_at floors9_1 h0 (by omega)
  rcases Nat.lt_or_ge p 39936 with h|h2
  · exact rangeOk_at floors9_2 h1 (by omega)
  exact rangeOk_at floors9_3 h2 (by omega)

end Domino.Motif.Bind.Rule.Lanes.Data
