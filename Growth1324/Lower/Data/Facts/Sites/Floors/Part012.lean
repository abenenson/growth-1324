module

public import Growth1324.Lower.Finite.Sites.Walks.RealStore
public import Growth1324.Lower.Data.Sites.Labels.Part012

/-! # The floor tests of all sites at the places 49152 to 53247 -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data

theorem floors12_0 : rangeOk (floorAt (read sites12)) 1024 49152 = true := by decide +kernel
theorem floors12_1 : rangeOk (floorAt (read sites12)) 1024 50176 = true := by decide +kernel
theorem floors12_2 : rangeOk (floorAt (read sites12)) 1024 51200 = true := by decide +kernel
theorem floors12_3 : rangeOk (floorAt (read sites12)) 1024 52224 = true := by decide +kernel

theorem floors12 (p : ℕ) (lo : 49152 ≤ p) (hi : p < 53248) : floorAt (read sites12) p = true := by
  rcases Nat.lt_or_ge p 50176 with h|h0
  · exact rangeOk_at floors12_0 lo (by omega)
  rcases Nat.lt_or_ge p 51200 with h|h1
  · exact rangeOk_at floors12_1 h0 (by omega)
  rcases Nat.lt_or_ge p 52224 with h|h2
  · exact rangeOk_at floors12_2 h1 (by omega)
  exact rangeOk_at floors12_3 h2 (by omega)

end Domino.Motif.Bind.Rule.Lanes.Data
