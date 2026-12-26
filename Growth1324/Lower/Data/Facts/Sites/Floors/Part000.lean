module

public import Growth1324.Lower.Finite.Sites.Walks.RealStore
public import Growth1324.Lower.Data.Sites.Labels.Part000

/-! # The floor tests of all sites at the places 1 to 4095 -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data

theorem floors0_0 : rangeOk (floorAt (read sites0)) 1023 1 = true := by decide +kernel
theorem floors0_1 : rangeOk (floorAt (read sites0)) 1024 1024 = true := by decide +kernel
theorem floors0_2 : rangeOk (floorAt (read sites0)) 1024 2048 = true := by decide +kernel
theorem floors0_3 : rangeOk (floorAt (read sites0)) 1024 3072 = true := by decide +kernel

theorem floors0 (p : ℕ) (lo : 1 ≤ p) (hi : p < 4096) : floorAt (read sites0) p = true := by
  rcases Nat.lt_or_ge p 1024 with h|h0
  · exact rangeOk_at floors0_0 lo (by omega)
  rcases Nat.lt_or_ge p 2048 with h|h1
  · exact rangeOk_at floors0_1 h0 (by omega)
  rcases Nat.lt_or_ge p 3072 with h|h2
  · exact rangeOk_at floors0_2 h1 (by omega)
  exact rangeOk_at floors0_3 h2 (by omega)

end Domino.Motif.Bind.Rule.Lanes.Data
