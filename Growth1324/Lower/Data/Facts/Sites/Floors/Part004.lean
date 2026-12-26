module

public import Growth1324.Lower.Finite.Sites.Walks.RealStore
public import Growth1324.Lower.Data.Sites.Labels.Part004

/-! # The floor tests of all sites at the places 16384 to 20479 -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data

theorem floors4_0 : rangeOk (floorAt (read sites4)) 1024 16384 = true := by decide +kernel
theorem floors4_1 : rangeOk (floorAt (read sites4)) 1024 17408 = true := by decide +kernel
theorem floors4_2 : rangeOk (floorAt (read sites4)) 1024 18432 = true := by decide +kernel
theorem floors4_3 : rangeOk (floorAt (read sites4)) 1024 19456 = true := by decide +kernel

theorem floors4 (p : ℕ) (lo : 16384 ≤ p) (hi : p < 20480) : floorAt (read sites4) p = true := by
  rcases Nat.lt_or_ge p 17408 with h|h0
  · exact rangeOk_at floors4_0 lo (by omega)
  rcases Nat.lt_or_ge p 18432 with h|h1
  · exact rangeOk_at floors4_1 h0 (by omega)
  rcases Nat.lt_or_ge p 19456 with h|h2
  · exact rangeOk_at floors4_2 h1 (by omega)
  exact rangeOk_at floors4_3 h2 (by omega)

end Domino.Motif.Bind.Rule.Lanes.Data
