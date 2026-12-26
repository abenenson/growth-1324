module

public import Growth1324.Lower.Finite.Runs.IntervalTable
public import Growth1324.Lower.Finite.Bills.StoredRows
public import Growth1324.Lower.Finite.Runs.StoredTables

/-! # The cuts of the bill store against the stored boxes

`cutFits` asks that a stored cut contains the box of the run behind it. A missing box fails. `cutsQ` tests this for all
cuts of one label on numbers: it starts at the box of the suffix behind the first position and goes on by the key that
each box has for the next suffix. `store_paths` turns the test of all rows into the premise `paths` of
`finite80_of_parts`, for any run table that agrees with the stored cuts. That the stored cuts are exactly the prior cuts
is the accepted test `Named`. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.Bind.KeepStore
open Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
open Rule BillTest Assembly

/-- `a ≤ b` for a stored end `a`. -/
def below : ℤ → ℕ → Bool
  | .ofNat a, b => Nat.ble a b
  | .negSucc _, _ => true

/-- `b ≤ a` for a stored end `a`. -/
def above : ℤ → ℕ → Bool
  | .ofNat a, b => Nat.ble b a
  | .negSucc _, _ => false

theorem below_le {a : ℤ} {b : ℕ} (h : below a b = true) : a ≤ (b:ℤ) := by
  cases a with
  | ofNat a => exact Int.ofNat_le.mpr (Nat.le_of_ble_eq_true h)
  | negSucc a => exact (Int.negSucc_lt_zero a).le.trans (Int.natCast_nonneg b)

theorem above_le {a : ℤ} {b : ℕ} (h : above a b = true) : (b:ℤ) ≤ a := by
  cases a with
  | ofNat a => exact Int.ofNat_le.mpr (Nat.le_of_ble_eq_true h)
  | negSucc a => exact absurd h Bool.false_ne_true

/-- The cut contains the box of the run behind it. -/
def cutFits (v : Code → Option Box) (p : Code) (c : Cut) : Bool :=
  match v (suffix p (max 1 c.k)) with
  | none => false
  | some e => below c.left e.lo && above c.right e.hi

/-! ## One label, on numbers -/

/-- Go on by `n` suffixes from the box word `w`. -/
noncomputable def hop (t : Bank) (f : ℕ → Bool) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ ↦ ℕ → Bool) f fun _ ih w ↦ Matched.force (nextOf w) fun k ↦ ask (t.seek k) ih

/-- The cuts from position `j` on. `w` is the box word of the suffix behind `j`. -/
noncomputable def cutsQ (t : Bank) : List Cut → ℕ → ℕ → Bool :=
  List.rec (motive := fun _ ↦ ℕ → ℕ → Bool) (fun _ _ ↦ true) fun c _ ih j w ↦
    Matched.force (Nat.max 1 c.k) fun m ↦ Nat.ble j m && hop t (fun w ↦
      (below c.left (boxOf w).lo && above c.right (boxOf w).hi) && ih m w) (Nat.sub m j) w

/-- One row, by the key of its label. -/
noncomputable def cutRow (t : Bank) (p : Code) (l : List Cut) : Bool :=
  (Nat.ble p.length 18 && p.all (Nat.blt · 31)) &&
    Matched.force (mark (suffix p 1)) fun k ↦ ask (t.seek k) fun w ↦ cutsQ t l 1 w

variable {t : Bank} {p : Code}

theorem hop_sound (ok : t.all good = true) (hp : Small p) {f : ℕ → Bool} {n j w : ℕ}
    (at' : t.seek (mark (suffix p j)) = some w) (go : hop t f n w = true) :
    ∃ w', t.seek (mark (suffix p (j+n))) = some w' ∧ f w' = true := by
  induction n generalizing j w with
  | zero => exact ⟨w,at',go⟩
  | succ n ih =>
    change (Matched.force (nextOf w) fun k ↦ ask (t.seek k) (hop t f n)) = true at go
    rw [force_eq] at go
    obtain ⟨u,hu,go⟩ := ask_eq go
    have next : nextOf w = mark (suffix (suffix p j) 1) := (good_seek ok (small_part hp _ _) at').2.1
    rw [next,suffix_next] at hu
    obtain ⟨w',h,go⟩ := ih hu go
    exact ⟨w',by rw [show j+(n+1) = j+1+n by omega]; exact h,go⟩

theorem cutsQ_sound (ok : t.all good = true) (hp : Small p) {l : List Cut} {j w : ℕ}
    (at' : t.seek (mark (suffix p j)) = some w) (go : cutsQ t l j w = true) :
    ∀ c ∈ l, cutFits t.shelf.read p c = true := by
  induction l generalizing j w with
  | nil => simp
  | cons c l ih =>
    change (Matched.force (Nat.max 1 c.k) fun m ↦ Nat.ble j m && hop t (fun w ↦
      (below c.left (boxOf w).lo && above c.right (boxOf w).hi) && cutsQ t l m w) (Nat.sub m j) w) = true at go
    rw [force_eq,Bool.and_eq_true] at go
    obtain ⟨le,go⟩ := go
    have le : j ≤ max 1 c.k := Nat.le_of_ble_eq_true le
    obtain ⟨u,hu,go⟩ := hop_sound ok hp at' go
    have e : j+Nat.sub (Nat.max 1 c.k) j = max 1 c.k := Nat.add_sub_cancel' le
    rw [e] at hu
    rw [Bool.and_eq_true] at go
    have read : t.shelf.read (suffix p (max 1 c.k)) = some (boxOf u) := Bank.shelf_read (small_part hp _ _) hu
    intro d hd
    rcases List.mem_cons.mp hd with rfl|hd
    · rw [cutFits,read]
      exact go.1
    · exact ih hu go.2 d hd

theorem cutRow_sound (ok : t.all good = true) {l : List Cut} (go : cutRow t p l = true) :
    ∀ c ∈ l, cutFits t.shelf.read p c = true := by
  rw [cutRow,Bool.and_eq_true,Bool.and_eq_true,force_eq] at go
  obtain ⟨⟨len,small⟩,go⟩ := go
  have hp : Small p := ⟨Nat.le_of_ble_eq_true len,fun d hd ↦ Nat.blt_eq.mp (List.all_eq_true.mp small d hd)⟩
  obtain ⟨w,hw,go⟩ := ask_eq go
  exact cutsQ_sound ok hp hw go

/-! ## Ranges of rows -/

/-- Row `j` of the store. A missing row fails. -/
noncomputable def rowFits (t : Bank) (cell : ℕ → Ticks.Cell) (rows : ℕ → Option BillRow) (j : ℕ) : Bool :=
  Option.rec (motive := fun _ ↦ Bool) false
    (fun r ↦ Matched.force (cell j).key fun x ↦ cutRow t (Ticks.unkey 19 x []) r.cuts) (rows j)

/-- The rows `j, …, j+n-1`. -/
noncomputable def rowsFit (t : Bank) (cell : ℕ → Ticks.Cell) (rows : ℕ → Option BillRow) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ ↦ ℕ → Bool) (fun _ ↦ true) fun _ ih j ↦
    rowFits t cell rows j && Matched.force (Nat.succ j) ih

/-- The cuts of the rows `a, …, a+n-1` contain the boxes of their runs. -/
def Fits (v : Code → Option Box) (cell : ℕ → Ticks.Cell) (rows : ℕ → Option BillRow) (a n : ℕ) : Prop :=
  ∀ j, a ≤ j → j < a+n → ∃ r, rows j = some r ∧ ∀ c ∈ r.cuts, cutFits v (cell j).label c = true

variable {v : Code → Option Box} {cell : ℕ → Ticks.Cell} {rows : ℕ → Option BillRow} {a n m : ℕ}

theorem Fits.of (ok : t.all good = true) (h : rowsFit t cell rows n a = true) :
    Fits t.shelf.read cell rows a n := by
  induction n generalizing a with
  | zero => intro j lo hi; omega
  | succ n ih =>
    change (rowFits t cell rows a && Matched.force (Nat.succ a) (rowsFit t cell rows n)) = true at h
    rw [Bool.and_eq_true,force_eq] at h
    intro j lo hi
    rcases lo.eq_or_lt with rfl|lt
    · have now := h.1
      unfold rowFits at now
      cases hr : rows a with
      | none => rw [hr] at now; exact absurd now Bool.false_ne_true
      | some r =>
        rw [hr] at now
        change (Matched.force (cell a).key fun x ↦ cutRow t (Ticks.unkey 19 x []) r.cuts) = true at now
        rw [force_eq] at now
        exact ⟨r,rfl,cutRow_sound ok now⟩
    · exact ih h.2 j lt (by omega)

/-- Adjacent ranges join. -/
theorem Fits.join (h : Fits v cell rows a n) (u : Fits v cell rows (a+n) m) : Fits v cell rows a (n+m) :=
  fun j lo hi ↦ (Nat.lt_or_ge j (a+n)).elim (h j lo) fun ge ↦ u j ge (by omega)

/-- One passing cut, for a run table that has the same ends. -/
theorem cut_ok {T : RunTable} {p : Code} {c : Cut} (fits : cutFits v p c = true) (left : c.left = T.left p c.k)
    (right : c.right = T.right p c.k) : cutOK v T p c.k = true := by
  unfold cutFits at fits
  unfold cutOK
  split at fits
  · contradiction
  rename_i e he
  rw [he]
  rw [Bool.and_eq_true] at fits
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨left ▸ below_le fits.1,right ▸ above_le fits.2⟩

/-- **The premise `paths`** for the sheet of a store of copies, from three finite tests. -/
theorem store_paths {ps : List (Code × Mark)} {S lo hi u w depth : ℕ} {F : Ticks.Frame} (law : F.Law ps)
    (h : Ticks.RangeLaw S lo hi F cell 0 n u w) (deep : n ≤ 2^depth)
    (named : Named (Ticks.tableOf cell 0 n depth) cell rows 0 n) {T : RunTable} (agrees : Agrees T cell rows n)
    (fits : Fits v cell rows 0 n) : PathLaw v (picksOf (Ticks.sheetOf law h)) T := by
  intro x hx k hk
  obtain ⟨j,at'⟩ := List.mem_iff_getElem?.mp hx
  have hj : j < n := by
    have lt := (List.getElem?_eq_some_iff.mp at').1
    rwa [store_length] at lt
  have l := store_label law h at'
  obtain ⟨r,hr,_,_,_,_,all,_⟩ := name_row (store_places law h deep) (store_ends law h)
    (named j (Nat.zero_le j) (by omega))
  obtain ⟨r',hr',ok⟩ := fits j (Nat.zero_le j) (by omega)
  obtain rfl := Option.some.inj (hr.symm.trans hr')
  rw [← priorList_eq,List.mem_toFinset,l,← all] at hk
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hk
  obtain ⟨left,right⟩ := agrees j r hj hr c hc
  rw [l]
  exact cut_ok (ok c hc) left right

end Domino.Motif.Bind.KeepStore
