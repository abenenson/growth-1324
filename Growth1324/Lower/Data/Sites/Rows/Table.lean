module

public import Growth1324.Lower.Data.Sites.Rows.Part000
public import Growth1324.Lower.Data.Sites.Rows.Part001
public import Growth1324.Lower.Data.Sites.Rows.Part002
public import Growth1324.Lower.Data.Sites.Rows.Part003
public import Growth1324.Lower.Data.Sites.Rows.Part004
public import Growth1324.Lower.Data.Sites.Rows.Part005
public import Growth1324.Lower.Data.Sites.Rows.Part006
public import Growth1324.Lower.Data.Sites.Rows.Part007

/-! # All kept rows of the eighty sites

Two words for each of the 14743 rows, joined from eight parts. `first_ok` and `second_ok` say that every row is there
with its five positive floors at every site. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data
open SiteWords (Bank)

noncomputable def kept : Bank := .fork 16383
  (.fork 8191 (.fork 4095 kept0 kept1) (.fork 12287 kept2 kept3))
  (.fork 24575 (.fork 20479 kept4 kept5) (.fork 28671 kept6 kept7))

/-- Exactly 29486 words, two for each row. -/
theorem kept_ok : holdsBy keptOk kept 0 29486 = true :=
  holdsBy_fork (holdsBy_fork (holdsBy_fork kept0_ok kept1_ok) (holdsBy_fork kept2_ok kept3_ok))
    (holdsBy_fork (holdsBy_fork kept4_ok kept5_ok) (holdsBy_fork kept6_ok kept7_ok))

theorem first_ok (k : ℕ) (hk : k < 14743) : firstOk (read kept (2*k)) = true := by
  have h := (holdsBy_read kept_ok (Nat.zero_le (2*k)) (by omega)).2
  have e : Nat.mod (2*k) 2 = 0 := Nat.mul_mod_right 2 k
  rw [keptOk,e] at h
  exact h

theorem second_ok (k : ℕ) (hk : k < 14743) : secondOk (read kept (2*k+1)) = true := by
  have h := (holdsBy_read kept_ok (Nat.zero_le (2*k+1)) (by omega)).2
  have e : Nat.mod (2*k+1) 2 = 1 := Nat.mul_add_mod 2 k 1
  rw [keptOk,e] at h
  exact h

end Domino.Motif.Bind.Rule.Lanes.Data
