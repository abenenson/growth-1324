module

public import Growth1324.Lower.Finite.Sites.Walks.RealStore
public import Growth1324.Lower.Data.Sites.Labels.Part011

/-! # The floor tests of all sites at the places 45056 to 49151 -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data

theorem floors11_0 : rangeOk (floorAt (read sites11)) 1024 45056 = true := by decide +kernel
theorem floors11_1 : rangeOk (floorAt (read sites11)) 1024 46080 = true := by decide +kernel
theorem floors11_2 : rangeOk (floorAt (read sites11)) 1024 47104 = true := by decide +kernel
theorem floors11_3 : rangeOk (floorAt (read sites11)) 1024 48128 = true := by decide +kernel

theorem floors11 (p : ℕ) (lo : 45056 ≤ p) (hi : p < 49152) : floorAt (read sites11) p = true := by
  rcases Nat.lt_or_ge p 46080 with h|h0
  · exact rangeOk_at floors11_0 lo (by omega)
  rcases Nat.lt_or_ge p 47104 with h|h1
  · exact rangeOk_at floors11_1 h0 (by omega)
  rcases Nat.lt_or_ge p 48128 with h|h2
  · exact rangeOk_at floors11_2 h1 (by omega)
  exact rangeOk_at floors11_3 h2 (by omega)

end Domino.Motif.Bind.Rule.Lanes.Data
