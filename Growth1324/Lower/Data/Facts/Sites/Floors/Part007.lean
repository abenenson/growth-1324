module

public import Growth1324.Lower.Finite.Sites.Walks.RealStore
public import Growth1324.Lower.Data.Sites.Labels.Part007

/-! # The floor tests of all sites at the places 28672 to 32767 -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data

theorem floors7_0 : rangeOk (floorAt (read sites7)) 1024 28672 = true := by decide +kernel
theorem floors7_1 : rangeOk (floorAt (read sites7)) 1024 29696 = true := by decide +kernel
theorem floors7_2 : rangeOk (floorAt (read sites7)) 1024 30720 = true := by decide +kernel
theorem floors7_3 : rangeOk (floorAt (read sites7)) 1024 31744 = true := by decide +kernel

theorem floors7 (p : ℕ) (lo : 28672 ≤ p) (hi : p < 32768) : floorAt (read sites7) p = true := by
  rcases Nat.lt_or_ge p 29696 with h|h0
  · exact rangeOk_at floors7_0 lo (by omega)
  rcases Nat.lt_or_ge p 30720 with h|h1
  · exact rangeOk_at floors7_1 h0 (by omega)
  rcases Nat.lt_or_ge p 31744 with h|h2
  · exact rangeOk_at floors7_2 h1 (by omega)
  exact rangeOk_at floors7_3 h2 (by omega)

end Domino.Motif.Bind.Rule.Lanes.Data
