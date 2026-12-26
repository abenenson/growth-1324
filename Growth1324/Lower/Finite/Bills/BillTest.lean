module

public import Growth1324.Lower.Finite.Walks.IndexedChoice

/-! # The bill law from short tests on ranges of rows

`BillLaw` uses `pickOf` on proper prefixes, which can require searching the whole list. Here the
law uses two indexed tests for the rows and a separate `startOk` test for the seed and chain.

* `cutsOk` does not depend on the site. For each paid row it recomputes from the digits which beginnings are
  picked and compares the result with a stored list of cuts, with both ends of every run, the budget and the
  lower bound of the retained sum. Each listed nonempty beginning is checked at its stored place. An
  unlisted one must be missing from the pick table. So the list is never trusted.
* `billsOk` is run for each site. It reads the discount and the bills by place and tests the three inequalities.

A read of a missing entry gives `none` and refuses the row. Both tests speak of rows `a, …, a+n-1`, and
`BillRange.join` puts adjacent ranges together. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.Bind.BillTest
open Finset Checker Checker.Direct Rule
noncomputable section

/-! ## Reading a list by place -/

/-- `read` gives the entries of `l`, counted from `a`. The entries are proved to be present. -/
def Reads {α : Type} (read : ℕ → Option α) (a : ℕ) (l : List α) : Prop :=
  ∀ j e, l[j]? = some e → read (a+j) = some e

namespace Reads
variable {α : Type} {read : ℕ → Option α} {a : ℕ} {l m : List α}

theorem get (h : Reads read 0 l) (i : Fin l.length) : read i.val = some (l.get i) := by
  have r := h i.val (l.get i) (List.getElem?_eq_getElem i.isLt)
  rwa [Nat.zero_add] at r

/-- Parts of a list can be read by separate tests. -/
theorem append (h : Reads read a l) (u : Reads read (a+l.length) m) : Reads read a (l++m) := by
  intro j e hj
  rcases Nat.lt_or_ge j l.length with lt|ge
  · exact h j e (by rwa [List.getElem?_append_left lt] at hj)
  rw [List.getElem?_append_right ge] at hj
  have r := u _ e hj
  rwa [show a+l.length+(j-l.length) = a+j by omega] at r

/-- One pass over the list. -/
def test [DecidableEq α] (read : ℕ → Option α) : ℕ → List α → Bool
  | _, [] => true
  | a, e::l => decide (read a = some e) && test read (a+1) l

theorem of_test [DecidableEq α] (h : test read a l = true) : Reads read a l := by
  induction l generalizing a with
  | nil => intro j e hj; simp at hj
  | cons b l ih =>
    rw [test,Bool.and_eq_true,decide_eq_true_eq] at h
    intro j e hj
    cases j with
    | zero =>
      rw [List.getElem?_cons_zero] at hj
      exact h.1.trans hj
    | succ j =>
      rw [List.getElem?_cons_succ] at hj
      have r := ih h.2 j e hj
      rwa [show a+1+j = a+(j+1) by omega] at r

/-- A list that is written by a rule needs no pass at all. -/
theorem of_range (f : ℕ → α) (n : ℕ) :
    Reads (fun j ↦ bif Nat.blt j n then some (f j) else none) 0 ((List.range n).map f) := by
  intro j e hj
  rw [List.getElem?_map] at hj
  rcases Nat.lt_or_ge j n with lt|ge
  · rw [List.getElem?_range lt,Option.map_some] at hj
    simpa [lt] using hj
  · simp [ge] at hj

end Reads

/-! ## The list of picks and its table -/

section Places
variable {κ : Type}

/-- Row `j` of the list stands at place `j` of the table, and the keys increase. -/
structure Places (t : PickTable ℕ) (L : List (Code × κ)) : Prop where
  up : ∀ i, i+1 < t.size → t.key i < t.key (i+1)
  size : t.size ≤ 2^t.depth
  len : L.length = t.size
  row : ∀ j x, L[j]? = some x → codeKey x.1 = some (t.key j) ∧ t.val j = j

variable {t : PickTable ℕ} {L : List (Code × κ)}

/-- `pickOk` for the list of row numbers is enough, whatever the rows carry. -/
theorem places_of {N : List (Code × ℕ)} (same : ∀ j : ℕ, N[j]? = L[j]?.map fun x : Code × κ ↦ (x.1,j))
    (ok : t.pickOk N = true) : Places t L := by
  rw [PickTable.pickOk,Bool.and_eq_true,Nat.ble_eq] at ok
  obtain ⟨len,all⟩ := PickTable.rowsOk_sound ok.2
  simp only [Nat.zero_add] at len all
  have size : L.length = N.length := by
    refine le_antisymm (not_lt.mp fun lt ↦ ?_) (not_lt.mp fun lt ↦ ?_)
    · have e := same N.length
      rw [List.getElem?_eq_none le_rfl,List.getElem?_eq_getElem lt] at e
      simp at e
    · have e := same L.length
      rw [List.getElem?_eq_none le_rfl,List.getElem?_eq_getElem lt] at e
      simp at e
  refine ⟨fun i hi ↦ (all i _ (List.getElem?_eq_getElem (by omega))).2.2 hi,ok.1,size.trans len,
    fun j x hj ↦ ?_⟩
  obtain ⟨k,v,_⟩ := all j (x.1,j) (by rw [same,hj]; rfl)
  exact ⟨k,v.symm⟩

namespace Places

theorem at_key (h : Places t L) {j : ℕ} (hj : j < t.size) :
    t.place (t.key j) = j ∧ t.hits (t.key j) = true := by
  have e : t.place (t.key j) = j :=
    PickTable.seek_eq h.up hj _ _ (Nat.zero_le _) (by have := h.size; omega)
  exact ⟨e,t.hits_iff.mpr (by rw [e]; exact ⟨hj,rfl⟩)⟩

theorem val (h : Places t L) {j : ℕ} (hj : j < t.size) : t.val j = j :=
  (h.row j _ (List.getElem?_eq_getElem (h.len.symm ▸ hj))).2

/-- A place whose key is that of the code. -/
theorem find_at (h : Places t L) {c : Code} {j : ℕ} (hj : j < t.size) (hc : codeKey c = some (t.key j)) :
    t.find c = some j := by
  simp [PickTable.find,hc,h.at_key hj,h.val hj]

theorem find_row (h : Places t L) {j : ℕ} {x : Code × κ} (hj : L[j]? = some x) : t.find x.1 = some j :=
  h.find_at (h.len ▸ (List.getElem?_eq_some_iff.mp hj).1) (h.row j x hj).1

/-- The table knows which codes are picked. -/
theorem picked (h : Places t L) (c : Code) : pickOf L c ≠ none ↔ t.find c ≠ none := by
  constructor
  · intro ne
    obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp ne
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp (pickOf_mem hi)
    rw [h.find_row hj]
    simp
  · intro ne
    unfold PickTable.find at ne
    split at ne
    · rename_i x hx
      cases ok : t.hits x with
      | false => simp [ok] at ne
      | true =>
        obtain ⟨lt,eq⟩ := t.hits_iff.mp ok
        have e := List.getElem?_eq_getElem (l := L) (h.len.symm ▸ lt)
        have k := (h.row _ _ e).1
        rw [eq] at k
        have same := codeKey_inj k hx
        rw [pickOf,ne_eq,Option.map_eq_none_iff,List.find?_eq_none]
        exact fun no ↦ no _ (List.mem_of_getElem? e) (by simp [same])
    · exact absurd rfl ne

end Places
end Places

/-! ## The rows that all sites share -/

/-- One cut: the length of the beginning, its place among the picks and both ends of the run after it.
The place of the empty beginning is not read. -/
structure Cut where
  k : ℕ
  place : ℕ
  left : ℤ
  right : ℤ

/-- What the bills of a paid label need at every site. -/
structure BillRow where
  budget : ℤ
  source : ℕ
  keep : ℤ
  cuts : List Cut

/-- For digits below 32, `codeKey` returns the given raw key. -/
theorem codeKey_of {p : Code} {x : ℕ} (small : ∀ d ∈ p, d < 32) (hx : rawKey p = x) : codeKey p = some x := by
  have e : (p.all (Nat.blt · 32)) = true := List.all_eq_true.mpr fun d hd ↦ Nat.blt_eq.mpr (small d hd)
  rw [codeKey,e,Bool.cond_true,hx]

/-- Walk along the digits of `p`. `x` is the key of the beginning of length `k`, and the digit list is what
follows that beginning. -/
def walk (t : PickTable ℕ) (T : RunTable) (p : Code) : ℕ → ℕ → List ℕ → List Cut → Bool
  | _, _, [], l => l.isEmpty
  | k, x, d::ds, [] => Nat.blt d 32 && Nat.blt 0 k && !t.hits x && walk t T p (k+1) (32*x+d) ds []
  | k, x, d::ds, c::cs => Nat.blt d 32 &&
      bif Nat.beq c.k k then
        (Nat.beq k 0 || (Nat.blt c.place t.size && Nat.beq (t.key c.place) x)) &&
          Int.beq' c.left (T.left p k) && Int.beq' c.right (T.right p k) && walk t T p (k+1) (32*x+d) ds cs
      else Nat.blt 0 k && !t.hits x && walk t T p (k+1) (32*x+d) ds (c::cs)

/-- What the walk proves of one listed cut. -/
structure CutLaw (t : PickTable ℕ) (T : RunTable) (p : Code) (c : Cut) : Prop where
  left : c.left = T.left p c.k
  right : c.right = T.right p c.k
  found : c.k ≠ 0 → p.take c.k ≠ [] ∧ t.find (p.take c.k) = some c.place

section Shared
variable {κ : Type} {t : PickTable ℕ} {L : List (Code × κ)} {T : RunTable}

/-- Filter the `n` lengths starting at `k` by the predicate of `priorN`, in increasing order. -/
def priorList (L : List (Code × κ)) (p : Code) (k n : ℕ) : List ℕ :=
  (List.range' k n).filter fun i ↦ decide (i = 0) || (pickOf L (p.take i)).isSome

theorem priorList_eq (p : Code) : (priorList L p 0 p.length).toFinset = priorN L p := by
  ext i
  simp [priorList,priorN,List.mem_range',Option.isSome_iff_ne_none]

theorem priorList_nodup (p : Code) (k n : ℕ) : (priorList L p k n).Nodup :=
  List.Nodup.filter _ (List.nodup_range' ..)

/-- **The listed cuts are the prior cuts from `k` up to but excluding `p.length`**, with their run endpoints. -/
theorem walk_sound (h : Places t L) {p pre ds : Code} {k x : ℕ} {l : List Cut} (e : p = pre++ds)
    (hk : pre.length = k) (hx : rawKey pre = x) (small : ∀ d ∈ pre, d < 32)
    (ok : walk t T p k x ds l = true) :
    l.map Cut.k = priorList L p k ds.length ∧ ∀ c ∈ l, CutLaw t T p c := by
  induction ds generalizing pre k x l with
  | nil =>
    rw [walk,List.isEmpty_iff] at ok
    subst ok
    exact ⟨rfl,by simp⟩
  | cons d ds ih =>
    have here : p.take k = pre := by rw [e,← hk,List.take_left]
    have key : codeKey pre = some x := codeKey_of small hx
    have next (hd : d < 32) {l' : List Cut} (go : walk t T p (k+1) (32*x+d) ds l' = true) :=
      ih (pre := pre++[d]) (l := l') (by rw [e]; simp) (by simp [hk]) (by rw [← hx]; simp [rawKey])
        (by simpa [or_imp,forall_and] using ⟨small,hd⟩) go
    have skip (pos : 0 < k) (no : t.hits x = false) :
        priorList L p k (d::ds).length = priorList L p (k+1) ds.length := by
      have gone : pickOf L (p.take k) = none := by
        by_contra ne
        refine (h.picked _).mp ne ?_
        rw [here]
        simp [PickTable.find,key,no]
      rw [priorList,List.length_cons,List.range'_succ,List.filter_cons_of_neg]
      · rfl
      simp [gone,pos.ne']
    cases l with
    | nil =>
      simp only [walk,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at ok
      obtain ⟨⟨⟨hd,pos⟩,no⟩,go⟩ := ok
      rw [skip pos no]
      exact next hd go
    | cons c cs =>
      rw [walk,Bool.and_eq_true,Nat.blt_eq] at ok
      obtain ⟨hd,ok⟩ := ok
      cases eq : Nat.beq c.k k with
      | false =>
        simp only [eq,Bool.cond_false,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at ok
        obtain ⟨⟨pos,no⟩,go⟩ := ok
        rw [skip pos no]
        exact next hd go
      | true =>
        have eq := Nat.eq_of_beq_eq_true eq
        simp only [eq,Nat.beq_refl,Bool.cond_true,Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq,Nat.blt_eq,
          Int.beq'_eq] at ok
        obtain ⟨⟨⟨own,left⟩,right⟩,go⟩ := ok
        obtain ⟨names,laws⟩ := next hd go
        have found (ne : k ≠ 0) : t.find pre = some c.place := by
          obtain ⟨lt,same⟩ := own.resolve_left ne
          exact h.find_at lt (key.trans (congrArg some same.symm))
        constructor
        · rw [List.map_cons,names,priorList,priorList,List.length_cons,List.range'_succ,List.filter_cons_of_pos,eq]
          by_cases z : k = 0
          · simp [z]
          have ne : pickOf L (p.take k) ≠ none := (h.picked _).mpr (by rw [here,found z]; simp)
          simp [Option.isSome_iff_ne_none,ne]
        intro a ha
        rcases List.mem_cons.mp ha with rfl|ha
        · refine ⟨by rw [eq]; exact left,by rw [eq]; exact right,fun ne ↦ ?_⟩
          rw [eq] at ne ⊢
          rw [here]
          exact ⟨fun z ↦ ne (by rw [← hk,z]; rfl),found ne⟩
        exact laws a ha

/-- A stored row is right for the pick `a`. Nothing here depends on the site. -/
structure RowLaw (t : PickTable ℕ) (L : List (Code × κ)) (T : RunTable) (bud : κ → ℤ) (src : κ → ℕ)
    (a : Code × κ) (r : BillRow) : Prop where
  ne : a.1 ≠ []
  budget : r.budget = bud a.2
  source : r.source = src a.2
  keep : r.keep = T.keep a.1
  prior : r.cuts.map Cut.k = priorList L a.1 0 a.1.length
  cuts : ∀ c ∈ r.cuts, CutLaw t T a.1 c

/-- The test of a stored row against a label, its budget and the place of its source. -/
def BillRow.agrees (t : PickTable ℕ) (T : RunTable) (p : Code) (b : ℤ) (q : ℕ) (r : BillRow) : Bool :=
  !p.isEmpty && Int.beq' r.budget b && Nat.beq r.source q && Int.beq' r.keep (T.keep p) &&
    walk t T p 0 1 p r.cuts

theorem BillRow.agrees_sound (h : Places t L) {bud : κ → ℤ} {src : κ → ℕ} {a : Code × κ} {r : BillRow}
    (ok : r.agrees t T a.1 (bud a.2) (src a.2) = true) : RowLaw t L T bud src a r := by
  simp only [agrees,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff,Int.beq'_eq,
    Nat.beq_eq] at ok
  obtain ⟨⟨⟨⟨ne,b⟩,q⟩,k⟩,go⟩ := ok
  obtain ⟨names,laws⟩ := walk_sound h (pre := []) (by simp) rfl rfl (by simp) go
  exact ⟨ne,b,q,k,names,laws⟩

/-- The stored rows `a, …, a+n-1` are present and right. -/
def CutRange (t : PickTable ℕ) (L : List (Code × κ)) (T : RunTable) (bud : κ → ℤ) (src : κ → ℕ)
    (rows : ℕ → Option BillRow) (a n : ℕ) : Prop :=
  ∀ j, a ≤ j → j < a+n → ∃ x r, L[j]? = some x ∧ rows j = some r ∧ RowLaw t L T bud src x r

/-- The shared test of `n` rows from `j` on. `pick` gives the label, the budget and the source of a row.
A range that goes past the last pick is refused. -/
def cutsOk (t : PickTable ℕ) (T : RunTable) (pick : ℕ → Option (Code × ℤ × ℕ)) (rows : ℕ → Option BillRow) :
    ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, j =>
    (Nat.blt j t.size && match pick j, rows j with
      | some (p,b,q), some r => r.agrees t T p b q
      | _, _ => false) && cutsOk t T pick rows n (j+1)

theorem cutsOk_sound (h : Places t L) {bud : κ → ℤ} {src : κ → ℕ} {pick : ℕ → Option (Code × ℤ × ℕ)}
    (reads : ∀ j x, L[j]? = some x → pick j = some (x.1,bud x.2,src x.2))
    {rows : ℕ → Option BillRow} {a n : ℕ} (ok : cutsOk t T pick rows n a = true) :
    CutRange t L T bud src rows a n := by
  induction n generalizing a with
  | zero => intro j lo hi; omega
  | succ n ih =>
    rw [cutsOk,Bool.and_eq_true] at ok
    intro j lo hi
    rcases lo.eq_or_lt with rfl|lt
    · have now := ok.1
      rw [Bool.and_eq_true,Nat.blt_eq] at now
      obtain ⟨size,now⟩ := now
      have hx := List.getElem?_eq_getElem (l := L) (h.len.symm ▸ size)
      cases hr : rows a with
      | none => simp [hr] at now
      | some r =>
        rw [reads a _ hx,hr] at now
        exact ⟨_,r,hx,rfl,BillRow.agrees_sound h now⟩
    · exact ih ok.2 j lt (by omega)

/-- A page of a site may use a part of a shared range. -/
theorem CutRange.part {bud : κ → ℤ} {src : κ → ℕ} {rows : ℕ → Option BillRow} {a n b m : ℕ}
    (h : CutRange t L T bud src rows a n) (lo : a ≤ b) (hi : b+m ≤ a+n) : CutRange t L T bud src rows b m :=
  fun j l u ↦ h j (lo.trans l) (lt_of_lt_of_le u hi)

end Shared

/-! ## One site -/

/-- The stored columns of a site. The discount is read by source, the bills by the place of the pick.
An entry that is not stored reads as `none`. -/
structure BillColumns where
  discount : ℕ → Option ℤ
  lo : ℕ → Option ℤ
  hi : ℕ → Option ℤ
  seedLo : ℤ
  seedHi : ℤ

namespace BillColumns
variable (S : BillColumns)

/-- Both bills of the beginning at a cut. -/
def entry (c : Cut) : Option (ℤ × ℤ) :=
  bif Nat.beq c.k 0 then some (S.seedLo,S.seedHi) else
    match S.lo c.place, S.hi c.place with
    | some l, some h => some (l,h)
    | _, _ => none

/-- The same bills as a table that is read by code, for the plans. -/
def table (t : PickTable ℕ) : BillTable where
  lo p := bif p.isEmpty then S.seedLo else ((t.find p).bind S.lo).getD 0
  hi p := bif p.isEmpty then S.seedHi else ((t.find p).bind S.hi).getD 0

/-- The bills by code are those of the columns, wherever a column has an entry. -/
structure Fits (t : PickTable ℕ) (D : BillTable) : Prop where
  seedLo : D.lo [] = S.seedLo
  seedHi : D.hi [] = S.seedHi
  lo : ∀ p j v, p ≠ [] → t.find p = some j → S.lo j = some v → D.lo p = v
  hi : ∀ p j v, p ≠ [] → t.find p = some j → S.hi j = some v → D.hi p = v

theorem table_fits (t : PickTable ℕ) : S.Fits t (S.table t) where
  seedLo := rfl
  seedHi := rfl
  lo p j v ne hj hv := by simp [table,ne,hj,hv]
  hi p j v ne hj hv := by simp [table,ne,hj,hv]

end BillColumns

/-- `upperZ`, with the sign read from the stored form. -/
def topZ (a l h : ℤ) : ℤ :=
  match a with
  | .ofNat n => Int.ofNat n*h
  | .negSucc n => Int.negSucc n*l

theorem topZ_eq (a l h : ℤ) : topZ a l h = upperZ a l h := by
  cases a with
  | ofNat n => rw [topZ,upperZ,ite_eq_left (show (0:ℤ) ≤ Int.ofNat n from Int.natCast_nonneg n)]
  | negSucc n => rw [topZ,upperZ,ite_eq_right (not_le.mpr (Int.negSucc_lt_zero n))]

theorem topZ_low (a l h : ℤ) : topZ a h l = lowerZ a l h := by rw [topZ_eq]; rfl

/-- The upper and the lower sum over the listed cuts. -/
def owed (S : BillColumns) : List Cut → ℤ → ℤ → Option (ℤ × ℤ)
  | [], up, down => some (up,down)
  | c::cs, up, down =>
    match S.entry c with
    | some (l,h) => owed S cs (up+topZ h c.left c.right) (down+topZ l c.right c.left)
    | none => none

/-- The three inequalities of row `j` at one site. -/
def BillRow.paid (S : BillColumns) (j : ℕ) (r : BillRow) : Bool :=
  match S.discount r.source, S.lo j, S.hi j, owed S r.cuts 0 0 with
  | some w, some l, some h, some (up,down) =>
    Int.ble' (l*unit16) (r.budget*w-up) && Int.ble' (r.budget*w-down) (h*unit16) && Int.ble' 0 (r.keep+l)
  | _, _, _, _ => false

/-- The test of `n` rows from `j` on. -/
def billsOk (S : BillColumns) (rows : ℕ → Option BillRow) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, j =>
    (match rows j with
      | some r => r.paid S j
      | none => false) && billsOk S rows n (j+1)

section Site
variable {κ : Type} {t : PickTable ℕ} {L : List (Code × κ)} {T : RunTable} {S : BillColumns} {D : BillTable}

theorem owed_sound (fits : S.Fits t D) {p : Code} {l : List Cut} (laws : ∀ c ∈ l, CutLaw t T p c)
    {u d up down : ℤ} (h : owed S l u d = some (up,down)) :
    up = u+(l.map fun c ↦ upperZ (D.hi (p.take c.k)) (T.left p c.k) (T.right p c.k)).sum ∧
    down = d+(l.map fun c ↦ lowerZ (D.lo (p.take c.k)) (T.left p c.k) (T.right p c.k)).sum := by
  induction l generalizing u d with
  | nil =>
    rw [owed,Option.some.injEq,Prod.mk.injEq] at h
    simp [h.1,h.2]
  | cons c cs ih =>
    have law := laws c List.mem_cons_self
    rw [owed] at h
    split at h
    · rename_i a b e
      have ends : D.lo (p.take c.k) = a ∧ D.hi (p.take c.k) = b := by
        rw [BillColumns.entry] at e
        cases z : Nat.beq c.k 0 with
        | true =>
          rw [z,Bool.cond_true,Option.some.injEq,Prod.mk.injEq] at e
          rw [Nat.eq_of_beq_eq_true z,List.take_zero]
          exact ⟨fits.seedLo.trans e.1,fits.seedHi.trans e.2⟩
        | false =>
          rw [z,Bool.cond_false] at e
          obtain ⟨ne,found⟩ := law.found (Nat.ne_of_beq_eq_false z)
          split at e
          · rename_i a' b' ha hb
            rw [Option.some.injEq,Prod.mk.injEq] at e
            exact ⟨(fits.lo _ _ _ ne found ha).trans e.1,(fits.hi _ _ _ ne found hb).trans e.2⟩
          · contradiction
      obtain ⟨x,y⟩ := ih (fun c hc ↦ laws c (List.mem_cons_of_mem _ hc)) h
      rw [x,y,topZ_eq,topZ_low,law.left,law.right]
      simp only [List.map_cons,List.sum_cons,ends.1,ends.2]
      constructor <;> ring
    · contradiction

/-- The statement of `BillLaw` for one pick. -/
abbrev BillAt [DecidableEq κ] (L : List (Code × κ)) (bud w : κ → ℤ) (T : RunTable) (D : BillTable)
    (a : Code × κ) : Prop :=
  D.lo a.1*unit16 ≤ bud a.2*w a.2-
      ∑ k ∈ priorN L a.1, upperZ (D.hi (a.1.take k)) (T.left a.1 k) (T.right a.1 k) ∧
    bud a.2*w a.2-
      ∑ k ∈ priorN L a.1, lowerZ (D.lo (a.1.take k)) (T.left a.1 k) (T.right a.1 k) ≤
        D.hi a.1*unit16 ∧
    0 ≤ T.keep a.1+D.lo a.1

/-- Each list entry present at an index in `[a, a+n)` satisfies `BillAt`. -/
def BillRange [DecidableEq κ] (L : List (Code × κ)) (bud w : κ → ℤ) (T : RunTable) (D : BillTable)
    (a n : ℕ) : Prop :=
  ∀ j x, a ≤ j → j < a+n → L[j]? = some x → BillAt L bud w T D x

variable [DecidableEq κ] {bud w : κ → ℤ} {src : κ → ℕ} {rows : ℕ → Option BillRow} {a n m : ℕ}

omit [DecidableEq κ] in
/-- The sums of `BillLaw` run over the listed cuts. -/
theorem prior_sum {p : Code} {l : List Cut} (h : l.map Cut.k = priorList L p 0 p.length) (f : ℕ → ℤ) :
    ∑ k ∈ priorN L p, f k = (l.map fun c ↦ f c.k).sum := by
  rw [← priorList_eq,List.sum_toFinset f (priorList_nodup p 0 p.length),← h,List.map_map]
  rfl

theorem BillRow.paid_sound (places : Places t L) (fits : S.Fits t D)
    (discount : ∀ i v, S.discount (src i) = some v → w i = v) {j : ℕ} {x : Code × κ} (hx : L[j]? = some x)
    {r : BillRow} (law : RowLaw t L T bud src x r) (ok : r.paid S j = true) : BillAt L bud w T D x := by
  unfold paid at ok
  split at ok
  · rename_i v l h up down hv hl hh hs
    simp only [Bool.and_eq_true,Int.ble'_eq_true] at ok
    obtain ⟨⟨low,high⟩,safe⟩ := ok
    obtain ⟨u,d⟩ := owed_sound fits law.cuts hs
    rw [zero_add] at u d
    have own := places.find_row hx
    rw [law.budget,u] at low
    rw [law.budget,d] at high
    rw [BillAt,discount x.2 v (law.source ▸ hv),fits.lo _ _ _ law.ne own hl,fits.hi _ _ _ law.ne own hh,
      prior_sum law.prior,prior_sum law.prior,← law.keep]
    exact ⟨low,high,safe⟩
  · contradiction

theorem billsOk_row (ok : billsOk S rows n a = true) {j : ℕ} (lo : a ≤ j) (hi : j < a+n) :
    ∃ r, rows j = some r ∧ r.paid S j = true := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    rw [billsOk,Bool.and_eq_true] at ok
    rcases lo.eq_or_lt with rfl|lt
    · have now := ok.1
      split at now
      · rename_i r hr
        exact ⟨r,hr,now⟩
      · contradiction
    · exact ih ok.2 lt (by omega)

/-- An accepted row has its discount and both of its bills. -/
theorem BillRow.paid_present {j : ℕ} {r : BillRow} (ok : r.paid S j = true) :
    (S.discount r.source).isSome = true ∧ (S.lo j).isSome = true ∧ (S.hi j).isSome = true := by
  unfold paid at ok
  split at ok
  · rename_i hv hl hh hs
    simp [hv,hl,hh]
  · contradiction

/-- **One page of one site**, from the shared test of its rows and the test of its bills. -/
theorem BillRange.of_tests (places : Places t L) (cuts : CutRange t L T bud src rows a n)
    (fits : S.Fits t D) (discount : ∀ i v, S.discount (src i) = some v → w i = v)
    (ok : billsOk S rows n a = true) : BillRange L bud w T D a n := by
  intro j x lo hi hx
  obtain ⟨y,r,hy,hr,law⟩ := cuts j lo hi
  obtain ⟨r',hr',pays⟩ := billsOk_row ok lo hi
  obtain rfl := Option.some.inj (hx.symm.trans hy)
  obtain rfl := Option.some.inj (hr.symm.trans hr')
  exact r.paid_sound places fits discount hx law pays

/-- Adjacent ranges join. The end of the first must be the start of the second. -/
theorem BillRange.join (h : BillRange L bud w T D a n) (u : BillRange L bud w T D (a+n) m) :
    BillRange L bud w T D a (n+m) := by
  intro j x lo hi hx
  rcases Nat.lt_or_ge j (a+n) with lt|ge
  · exact h j x lo lt hx
  · exact u j x ge (by omega) hx

/-- The conditions of `BillLaw` that do not speak of a row. -/
def startOk (S : BillColumns) (C : ChainTable) (b keep : ℤ) (q : ℕ) : Bool :=
  match S.discount q with
  | some w => Int.ble' (S.seedLo*unit16) (b*w) && Int.ble' (b*w) (S.seedHi*unit16) &&
      Int.ble' C.b (unit16+keep) && Int.ble' C.a (unit16+keep+S.seedLo)
  | none => false

/-- **The bill law**, unchanged, from all ranges and the start conditions. -/
theorem bill_law {seed : κ} {C : ChainTable} (fits : S.Fits t D)
    (discount : ∀ i v, S.discount (src i) = some v → w i = v)
    (start : startOk S C (bud seed) (T.keep []) (src seed) = true)
    (all : BillRange L bud w T D 0 n) (size : L.length ≤ n) : BillLaw L seed bud w T C D := by
  unfold startOk at start
  split at start
  · rename_i v hv
    simp only [Bool.and_eq_true,Int.ble'_eq_true] at start
    obtain ⟨⟨⟨x,y⟩,b⟩,c⟩ := start
    rw [BillLaw,discount seed v hv,fits.seedLo,fits.seedHi]
    refine ⟨⟨x,y⟩,b,c,fun a ha ↦ ?_⟩
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp ha
    exact all j a (Nat.zero_le _) (by have := (List.getElem?_eq_some_iff.mp hj).1; omega) hj
  · contradiction

end Site
end
end Domino.Motif.Bind.BillTest
