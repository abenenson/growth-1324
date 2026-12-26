module

public import Growth1324.Lower.Finite.Sites.Walks.RealStore
public import Growth1324.Lower.Data.Sites.Labels.Part005

/-! # The floor tests of all sites at the places 20480 to 24575 -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data

theorem floors5_0 : rangeOk (floorAt (read sites5)) 1024 20480 = true := by decide +kernel
theorem floors5_1 : rangeOk (floorAt (read sites5)) 1024 21504 = true := by decide +kernel
theorem floors5_2 : rangeOk (floorAt (read sites5)) 1024 22528 = true := by decide +kernel
theorem floors5_3 : rangeOk (floorAt (read sites5)) 1024 23552 = true := by decide +kernel

theorem floors5 (p : ℕ) (lo : 20480 ≤ p) (hi : p < 24576) : floorAt (read sites5) p = true := by
  rcases Nat.lt_or_ge p 21504 with h|h0
  · exact rangeOk_at floors5_0 lo (by omega)
  rcases Nat.lt_or_ge p 22528 with h|h1
  · exact rangeOk_at floors5_1 h0 (by omega)
  rcases Nat.lt_or_ge p 23552 with h|h2
  · exact rangeOk_at floors5_2 h1 (by omega)
  exact rangeOk_at floors5_3 h2 (by omega)

end Domino.Motif.Bind.Rule.Lanes.Data
