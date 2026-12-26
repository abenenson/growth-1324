module

public import Growth1324.Lower.Finite.Sites.Walks.RealStore
public import Growth1324.Lower.Data.Sites.Labels.Part002

/-! # The floor tests of all sites at the places 8192 to 12287 -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data

theorem floors2_0 : rangeOk (floorAt (read sites2)) 1024 8192 = true := by decide +kernel
theorem floors2_1 : rangeOk (floorAt (read sites2)) 1024 9216 = true := by decide +kernel
theorem floors2_2 : rangeOk (floorAt (read sites2)) 1024 10240 = true := by decide +kernel
theorem floors2_3 : rangeOk (floorAt (read sites2)) 1024 11264 = true := by decide +kernel

theorem floors2 (p : ℕ) (lo : 8192 ≤ p) (hi : p < 12288) : floorAt (read sites2) p = true := by
  rcases Nat.lt_or_ge p 9216 with h|h0
  · exact rangeOk_at floors2_0 lo (by omega)
  rcases Nat.lt_or_ge p 10240 with h|h1
  · exact rangeOk_at floors2_1 h0 (by omega)
  rcases Nat.lt_or_ge p 11264 with h|h2
  · exact rangeOk_at floors2_2 h1 (by omega)
  exact rangeOk_at floors2_3 h2 (by omega)

end Domino.Motif.Bind.Rule.Lanes.Data
