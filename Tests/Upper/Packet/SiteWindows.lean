import Growth1324.Upper.Check.Basis.Extra.SiteRuns

/-! Refusals of the packed test, on small invented rows and on the real tables.

By `wide_iff` the packed test refuses everything that the shared test refuses. The cases here show
that every lane, the reserve, the width check and the window ends are read. -/
open Lean Elab Command in
run_cmd do
  if autoImplicit.get (← getOptions) then throwError "autoImplicit is on"

namespace ExtraSites.Controls
open ExtraShare ExtraSites PayWalk
open P9Leaf (force)

/-- The packed test with columns `P`. -/
noncomputable def test {n : ℕ} (P : ℕ → Entry) (u : Fin n → Row) (i : Fin n) (w : Walk n) : Bool :=
  widen P fun W => wideSite W u i w

/-- An accepted case is accepted by the shared test. -/
theorem test_sound {n : ℕ} {P : ℕ → Entry} {u : Fin n → Row} {i : Fin n} {w : Walk n}
    (small : ∀ j, j < 48 → ∀ r, Small ((P j).row r)) (h : test P u i w = true) :
    ExtraShare.site u P 48 i w = true := by
  rw [test,widen_eq] at h
  exact wide_sound small h

/-! ### Invented rows

Every site has the features (1,1,0,0,0,0,0) and every weight is one half. Only coordinate 0 of a
basis row is used. -/

def rows (_ : Fin 2) : Row := ⟨4398046511105,4398046511105,4398046511104,4398046511104,
  4398046511104,4398046511104,4398046511104⟩
def still : Walk 2 := ⟨0,Vector.replicate 11 (1,536870912)⟩

/-- A basis row with value `v` at coordinate 0, with the bias `2^63`. -/
def low (v : ℕ) : Row := ⟨9223372036854775808+v,9223372036854775808,9223372036854775808,
  9223372036854775808,9223372036854775808,9223372036854775808,9223372036854775808⟩

/-- Reserve `o` is charged. All rows hold `v`, except that reserve 6 holds `s` and 7 holds `t`. -/
def flat (o v s t : ℕ) : Entry := ⟨o,1,low v,low v,low v,low v,low v,low v,low s,low t⟩

/-- Column `k` is `e` and the other 47 columns are `d`. -/
def swap (d e : Entry) (k j : ℕ) : Entry := cond (Nat.beq j k) e d

def good : Entry := flat 7 (2^40) (2^40) (2^40)

/-- All 48 columns hold with equality at reserve 7. -/
theorem all_tight : test (fun _ => good) rows 0 still = true := by decide +kernel

/-- **Threshold.** One unit less in one column is refused, in each of the 48 lanes. -/
theorem threshold : ∀ k : Fin 48,
    test (swap good (flat 7 (2^40) (2^40) (2^40-1)) k.val) rows 0 still = false := by
  decide +kernel

/-- **Wrong reserve.** The columns are accepted at their own reserve. One column at reserve 6 is
refused, in each of the 48 lanes. -/
theorem reserve : test (fun _ => flat 7 (2^40) (2^40-1) (2^40)) rows 0 still = true ∧
    ∀ k : Fin 48, test (swap (flat 7 (2^40) (2^40-1) (2^40)) (flat 6 (2^40) (2^40-1) (2^40)) k.val)
      rows 0 still = false := by
  decide +kernel

/-- **Wrong feature.** One unit short is accepted for a charge on a feature that is 0, and refused
for the charge on feature 1. -/
theorem feature_read :
    test (fun _ => { flat 7 (2^40) (2^40) (2^40-1) with axis := 2 }) rows 0 still = true ∧
    test (fun _ => flat 7 (2^40) (2^40) (2^40-1)) rows 0 still = false := by
  decide +kernel

def tall (_ : Fin 2) : Row := ⟨4398046511104,4398046511104+2^70,4398046511104,4398046511104,
  4398046511104,4398046511104,4398046511104⟩

/-- **Width.** A feature of `2^70` is refused by the width check alone. The shared test accepts
it. -/
theorem width : test (fun _ => flat 8 0 0 0) tall 0 still = false ∧
    ExtraShare.site tall (fun _ => flat 8 0 0 0) 48 0 still = true := by
  decide +kernel

/-- **Missing rows.** A row that is not stored reads as 0, which is below the bias. It is refused at
the site and at a close. -/
theorem missing_row :
    test (fun _ => good) (fun i => cond (Nat.beq i.val 0) (fieldsOf 0) (rows i)) 0 still = false ∧
    test (fun _ => good) (fun i => cond (Nat.beq i.val 1) (fieldsOf 0) (rows i)) 0 still = false := by
  decide +kernel

/-! ### The real tables with one change -/

/-- The real columns, with `f` applied to column `k`, at site `i` with its stored walk. -/
noncomputable def real (k : ℕ) (f : Entry → Entry) (i : ℕ) : Bool :=
  force basisWord fun b => widen (fun j => cond (Nat.beq j k) (f (column b j)) (column b j)) fun W =>
    packedAt W i

/-- Coordinate 0 of row 6 or 7, lower by `d`. -/
def cut6 (d : ℕ) (e : Entry) : Entry := { e with r6 := { e.r6 with c0 := Nat.sub e.r6.c0 d } }
def cut7 (d : ℕ) (e : Entry) : Entry := { e with r7 := { e.r7 with c0 := Nat.sub e.r7.c0 d } }

/-- **Threshold at real sites,** to one unit of one basis entry: the last site, a site whose features
lie across two parts of the table, and site 4665 in column 44 at reserve 6. -/
theorem real_threshold :
    real 23 (cut7 13194139) 16795 = true ∧ real 23 (cut7 13194140) 16795 = false ∧
    real 0 (cut7 13194139) 7332 = true ∧ real 0 (cut7 13194140) 7332 = false ∧
    real 44 (cut6 5210531) 4665 = true ∧ real 44 (cut6 5210532) 4665 = false := by
  decide +kernel

/-- **Wrong reserve at real sites.** Columns 4, 23 and 1 belong to the reserves 0, 3 and 0. -/
theorem real_reserve :
    real 4 (fun e => { e with owner := 0 }) 16795 = true ∧
    real 4 (fun e => { e with owner := 2 }) 16795 = false ∧
    real 23 (fun e => { e with owner := 3 }) 16795 = true ∧
    real 23 (fun e => { e with owner := 7 }) 16795 = false ∧
    real 1 (fun e => { e with owner := 0 }) 4665 = true ∧
    real 1 (fun e => { e with owner := 1 }) 4665 = false := by
  decide +kernel

/-! ### Windows -/

/-- **The last window is incomplete.** It has 412 sites, and there is no sixth window. -/
theorem last_group : Sharded.width 16796 4 = 412 ∧
    Sharded.window (n := 16796) (fun _ => true) 4 = true ∧
    Sharded.window (n := 16796) (fun _ => true) 5 = false := by
  decide +kernel

/-- Failures at 16384 and 16795 each reject window 4. A failure at 16383 rejects window 3 and leaves window 4 intact. -/
theorem last_ends :
    Sharded.window (n := 16796) (fun i => !Nat.beq i.val 16795) 4 = false ∧
    Sharded.window (n := 16796) (fun i => !Nat.beq i.val 16384) 4 = false ∧
    Sharded.window (n := 16796) (fun i => !Nat.beq i.val 16383) 4 = true ∧
    Sharded.window (n := 16796) (fun i => !Nat.beq i.val 16383) 3 = false := by
  decide +kernel

#print axioms test_sound
#print axioms all_tight
#print axioms threshold
#print axioms reserve
#print axioms feature_read
#print axioms width
#print axioms missing_row
#print axioms real_threshold
#print axioms real_reserve
#print axioms last_group
#print axioms last_ends
end ExtraSites.Controls
