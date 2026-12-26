module

public import Growth1324.Lower.Finite.Bills.SheetBills
public import Growth1324.Lower.Finite.Bills.EightySites
public import Growth1324.Lower.Finite.Copies.Stored.StoredCopies
public import Growth1324.Lower.Finite.Sites.EightySiteWord

/-! # The bills of a store of rows, at eighty sites

`lanesOf` reads the columns of all sites from words of `Growth1324.Lower.Finite.Sites.EightySiteWord`. A row
stores the ends of its runs, and a cut stores the place of its beginning. `namesOk` is the shared test without a
run table. A pick ends with its own length, so a beginning whose last digit is different needs no search.
`store_bills` is the premise `bills` of `finite80_of_parts`. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.Bind.BillTest
open Checker Checker.Direct Rule PackedSite SiteWords
noncomputable section

/-! ## Columns -/

/-- The columns of all sites. No paid bill is negative, so the negative parts are zero. -/
def lanesOf (bills fees : ℕ → Option ℕ) (seed : ℕ) : BillLanes where
  discount q := (fees q).map low
  lo j := (bills j).map fun z ↦ ⟨low z,.scalar 0⟩
  hi j := (bills j).map fun z ↦ ⟨high z,.scalar 0⟩
  seedLo := ⟨low seed,.scalar 0⟩
  seedHi := ⟨high seed,.scalar 0⟩

section Lanes
variable {bills fees : ℕ → Option ℕ} {seed : ℕ}

theorem site_lo (a : Fin 80) (j : ℕ) :
    ((lanesOf bills fees seed).site a).lo j = (bills j).map fun z ↦ Form.read a (low z) := by
  change ((bills j).map _).map _ = _
  rw [Option.map_map]
  exact congrArg (Option.map · (bills j)) (funext fun z ↦ sub_zero (Form.read a (low z)))

theorem site_hi (a : Fin 80) (j : ℕ) :
    ((lanesOf bills fees seed).site a).hi j = (bills j).map fun z ↦ Form.read a (high z) := by
  change ((bills j).map _).map _ = _
  rw [Option.map_map]
  exact congrArg (Option.map · (bills j)) (funext fun z ↦ sub_zero (Form.read a (high z)))

theorem site_fee (a : Fin 80) (q : ℕ) :
    ((lanesOf bills fees seed).site a).discount q = (fees q).map fun z ↦ Form.read a (low z) := by
  change ((fees q).map _).map _ = _
  rw [Option.map_map]
  rfl

end Lanes

/-! ## Stored rows -/

/-- A cut has 128 bits: left end 64, width of the run 32, place 16, length 16. -/
def cutAt (w i : ℕ) : Cut :=
  ⟨w >>> (128*i+112) % 2^16,w >>> (128*i+96) % 2^16,Int.ofNat (w >>> (128*i) % 2^64),
    Int.ofNat (w >>> (128*i) % 2^64+w >>> (128*i+64) % 2^32)⟩

def cutsAt (w : ℕ) : ℕ → ℕ → List Cut
  | 0, _ => []
  | n+1, i => cutAt w i :: cutsAt w n (i+1)

/-- Budget and source are those of the stored copy. The index has 32 bits for each row: the number of its cuts in
the first 8, and the place of the first one. The kept sum is not stored a second time: `store_bills` needs only
that it is not negative. -/
def rowAt (c : Ticks.Cell) (index cuts i : ℕ) : BillRow :=
  ⟨Int.ofNat c.budget,c.source,0,
    cutsAt cuts (index >>> (32*i) % 2^8) (index >>> (32*i+8) % 2^24)⟩

/-! ## The shared test without a run table -/

/-- As `walk`, but a beginning is searched only if its last digit `z` is its length. -/
def names (t : PickTable ℕ) : ℕ → ℕ → ℕ → List ℕ → List Cut → Bool
  | _, _, _, [], l => l.isEmpty
  | k, x, z, d::ds, [] => Nat.blt d 32 && (Nat.blt 0 k && (bif Nat.beq z k then !t.hits x else true)) &&
      names t (k+1) (32*x+d) d ds []
  | k, x, z, d::ds, c::cs => Nat.blt d 32 &&
      bif Nat.beq c.k k then
        (Nat.beq k 0 || (Nat.blt c.place t.size && Nat.beq (t.key c.place) x)) &&
          names t (k+1) (32*x+d) d ds cs
      else (Nat.blt 0 k && (bif Nat.beq z k then !t.hits x else true)) && names t (k+1) (32*x+d) d ds (c::cs)

section Names
variable {κ : Type} {t : PickTable ℕ} {L : List (Code × κ)}

/-- Every pick ends with its own length. -/
def Ends (L : List (Code × κ)) : Prop := ∀ x ∈ L, x.1[x.1.length-1]? = some x.1.length

/-- The listed cuts are the prior cuts from `k` onwards. Each nonzero cut has the place of its beginning. -/
theorem names_sound (h : Places t L) (ends : Ends L) {p pre ds : Code} {k x z : ℕ} {l : List Cut}
    (e : p = pre++ds) (hk : pre.length = k) (hx : rawKey pre = x) (small : ∀ d ∈ pre, d < 32)
    (last : 0 < k → pre[k-1]? = some z) (ok : names t k x z ds l = true) :
    l.map Cut.k = priorList L p k ds.length ∧
      ∀ c ∈ l, c.k ≠ 0 → p.take c.k ≠ [] ∧ t.find (p.take c.k) = some c.place := by
  induction ds generalizing pre k x z l with
  | nil =>
    rw [names,List.isEmpty_iff] at ok
    subst ok
    exact ⟨rfl,by simp⟩
  | cons d ds ih =>
    have here : p.take k = pre := by rw [e,← hk,List.take_left]
    have key : codeKey pre = some x := codeKey_of small hx
    have next (hd : d < 32) {l' : List Cut} (go : names t (k+1) (32*x+d) d ds l' = true) :=
      ih (pre := pre++[d]) (l := l') (by rw [e]; simp) (by simp [hk]) (by rw [← hx]; simp [rawKey])
        (by simpa [or_imp,forall_and] using ⟨small,hd⟩) (fun _ ↦ by simp [← hk]) go
    have skip (pos : 0 < k) (no : (bif Nat.beq z k then !t.hits x else true) = true) :
        priorList L p k (d::ds).length = priorList L p (k+1) ds.length := by
      have gone : pickOf L (p.take k) = none := by
        by_contra ne
        cases same : Nat.beq z k with
        | true =>
          rw [same,Bool.cond_true,Bool.not_eq_true'] at no
          refine (h.picked _).mp ne ?_
          rw [here]
          simp [PickTable.find,key,no]
        | false =>
          obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp ne
          have at' := ends _ (pickOf_mem hi)
          simp only [here,hk] at at'
          rw [last pos,Option.some.injEq] at at'
          exact Nat.ne_of_beq_eq_false same at'
      rw [priorList,List.length_cons,List.range'_succ,List.filter_cons_of_neg]
      · rfl
      simp [gone,pos.ne']
    cases l with
    | nil =>
      simp only [names,Bool.and_eq_true,Nat.blt_eq] at ok
      obtain ⟨⟨hd,pos,no⟩,go⟩ := ok
      rw [skip pos no]
      exact next hd go
    | cons c cs =>
      rw [names,Bool.and_eq_true,Nat.blt_eq] at ok
      obtain ⟨hd,ok⟩ := ok
      cases eq : Nat.beq c.k k with
      | false =>
        simp only [eq,Bool.cond_false,Bool.and_eq_true,Nat.blt_eq] at ok
        obtain ⟨⟨pos,no⟩,go⟩ := ok
        rw [skip pos no]
        exact next hd go
      | true =>
        have eq := Nat.eq_of_beq_eq_true eq
        simp only [eq,Nat.beq_refl,Bool.cond_true,Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq,
          Nat.blt_eq] at ok
        obtain ⟨own,go⟩ := ok
        obtain ⟨all,laws⟩ := next hd go
        have found (ne : k ≠ 0) : t.find pre = some c.place := by
          obtain ⟨lt,same⟩ := own.resolve_left ne
          exact h.find_at lt (key.trans (congrArg some same.symm))
        constructor
        · rw [List.map_cons,all,priorList,priorList,List.length_cons,List.range'_succ,List.filter_cons_of_pos,eq]
          by_cases z : k = 0
          · simp [z]
          have ne : pickOf L (p.take k) ≠ none := (h.picked _).mpr (by rw [here,found z]; simp)
          simp [Option.isSome_iff_ne_none,ne]
        intro a ha
        rcases List.mem_cons.mp ha with rfl|ha
        · intro ne
          rw [eq] at ne ⊢
          rw [here]
          exact ⟨fun z ↦ ne (by rw [← hk,z]; rfl),found ne⟩
        exact laws a ha

/-- Check budget, source, zero kept value and cut names. `name_row` identifies prior cuts under `Places` and `Ends`. -/
def nameOk (t : PickTable ℕ) (cell : ℕ → Ticks.Cell) (rows : ℕ → Option BillRow) (j : ℕ) : Bool :=
  match rows j with
  | some r => Nat.blt j t.size && ((Int.beq' r.budget (cell j).budget && Nat.beq r.source (cell j).source) &&
      (Int.beq' r.keep 0 && (!(cell j).label.isEmpty && names t 0 1 0 (cell j).label r.cuts)))
  | none => false

/-- The test of `n` rows from `j` on. -/
def namesOk (t : PickTable ℕ) (cell : ℕ → Ticks.Cell) (rows : ℕ → Option BillRow) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, j => nameOk t cell rows j && namesOk t cell rows n (j+1)

/-- The rows `a, …, a+n-1` pass the shared test. No statement about the list of picks is needed yet. -/
def Named (t : PickTable ℕ) (cell : ℕ → Ticks.Cell) (rows : ℕ → Option BillRow) (a n : ℕ) : Prop :=
  ∀ j, a ≤ j → j < a+n → nameOk t cell rows j = true

/-- The same for the payments at all sites. -/
def Paid (W : BillLanes) (rows : ℕ → Option BillRow) (a n : ℕ) : Prop :=
  ∀ j, a ≤ j → j < a+n → ∃ r, rows j = some r ∧ r.paidLanes W j = true

variable {cell : ℕ → Ticks.Cell} {rows : ℕ → Option BillRow} {W : BillLanes} {a n m : ℕ}

theorem Named.of (h : namesOk t cell rows n a = true) : Named t cell rows a n := by
  induction n generalizing a with
  | zero => intro j lo hi; omega
  | succ n ih =>
    rw [namesOk,Bool.and_eq_true] at h
    intro j lo hi
    rcases lo.eq_or_lt with rfl|lt
    · exact h.1
    · exact ih h.2 j lt (by omega)

theorem Paid.of (h : lanesOk W rows n a = true) : Paid W rows a n := by
  induction n generalizing a with
  | zero => intro j lo hi; omega
  | succ n ih =>
    rw [lanesOk,Bool.and_eq_true] at h
    intro j lo hi
    rcases lo.eq_or_lt with rfl|lt
    · have now := h.1
      split at now
      · rename_i r hr
        exact ⟨r,hr,now⟩
      · contradiction
    · exact ih h.2 j lt (by omega)

/-- Adjacent ranges join. -/
theorem Named.join (h : Named t cell rows a n) (u : Named t cell rows (a+n) m) : Named t cell rows a (n+m) :=
  fun j lo hi ↦ (Nat.lt_or_ge j (a+n)).elim (h j lo) fun ge ↦ u j ge (by omega)

theorem Paid.join (h : Paid W rows a n) (u : Paid W rows (a+n) m) : Paid W rows a (n+m) :=
  fun j lo hi ↦ (Nat.lt_or_ge j (a+n)).elim (h j lo) fun ge ↦ u j ge (by omega)

/-! ## Run tables that agree with the rows -/

/-- The stored ends are those of the run table. -/
def Agrees (T : RunTable) (cell : ℕ → Ticks.Cell) (rows : ℕ → Option BillRow) (n : ℕ) : Prop :=
  ∀ j r, j < n → rows j = some r → ∀ c ∈ r.cuts,
    c.left = T.left (cell j).label c.k ∧ c.right = T.right (cell j).label c.k

def endAt (f : Cut → ℤ) : List Cut → ℕ → ℤ
  | [], _ => 0
  | c::l, k => bif Nat.beq c.k k then f c else endAt f l k

theorem endAt_mem (f : Cut → ℤ) {l : List Cut} (once : (l.map Cut.k).Nodup) {c : Cut} (hc : c ∈ l) :
    endAt f l c.k = f c := by
  induction l with
  | nil => simp at hc
  | cons b l ih =>
    rw [List.map_cons,List.nodup_cons] at once
    rw [endAt]
    rcases List.mem_cons.mp hc with rfl|hc
    · rw [Nat.beq_refl,Bool.cond_true]
    · have ne : Nat.beq b.k c.k = false := Bool.eq_false_iff.mpr fun e ↦
        once.1 (Nat.eq_of_beq_eq_true e ▸ List.mem_map_of_mem hc)
      rw [ne,Bool.cond_false]
      exact ih once.2 hc

/-- The run table that reads the ends from the stored rows. The kept sums come from another table. -/
def runsOf (t : PickTable ℕ) (rows : ℕ → Option BillRow) (keep : Code → ℤ) : RunTable where
  left p k := match (t.find p).bind rows with
    | some r => endAt Cut.left r.cuts k
    | none => 0
  right p k := match (t.find p).bind rows with
    | some r => endAt Cut.right r.cuts k
    | none => 0
  keep := keep

section Row
variable (h : Places t L) (ends : Ends L) (same : ∀ j x, L[j]? = some x → x.1 = (cell j).label)
-- With correct places and final digits, a passing row has the stored budget, source and exact prior cut lengths.
include h ends in
theorem name_row {j : ℕ} (ok : nameOk t cell rows j = true) :
    ∃ r, rows j = some r ∧ r.budget = ((cell j).budget : ℤ) ∧ r.source = (cell j).source ∧ r.keep = 0 ∧
      (cell j).label ≠ [] ∧ r.cuts.map Cut.k = priorList L (cell j).label 0 (cell j).label.length ∧
      ∀ c ∈ r.cuts, c.k ≠ 0 → (cell j).label.take c.k ≠ [] ∧ t.find ((cell j).label.take c.k) = some c.place := by
  unfold nameOk at ok
  split at ok
  · rename_i r hr
    simp only [Bool.and_eq_true,Int.beq'_eq,Nat.beq_eq,Bool.not_eq_true',List.isEmpty_eq_false_iff] at ok
    obtain ⟨_,⟨b,q⟩,k,ne,go⟩ := ok
    obtain ⟨x,y⟩ := names_sound h ends (p := (cell j).label) (pre := []) (by simp) rfl rfl (by simp)
      (fun z ↦ absurd z (lt_irrefl 0)) go
    exact ⟨r,hr,b,q,k,ne,x,y⟩
  · contradiction

include h ends same in
/-- **The run table of the stored rows agrees with both endpoints of every stored cut in range.** -/
theorem runsOf_agrees (named : Named t cell rows 0 L.length) (keep : Code → ℤ) :
    Agrees (runsOf t rows keep) cell rows L.length := by
  intro j r hj hr c hc
  obtain ⟨r',hr',_,_,_,_,all,_⟩ := name_row h ends (named j (Nat.zero_le j) (by omega))
  obtain rfl := Option.some.inj (hr.symm.trans hr')
  have once : (r.cuts.map Cut.k).Nodup := all ▸ priorList_nodup _ _ _
  have x := List.getElem?_eq_getElem hj
  have find : t.find (cell j).label = some j := by rw [← same j _ x]; exact h.find_row x
  simp only [runsOf,find,Option.bind_some,hr,endAt_mem _ once hc,and_self]

end Row

/-- The start conditions read only two numbers of the chain. -/
theorem startOk_congr {S : BillColumns} {C C' : ChainTable} {b keep : ℤ} {q : ℕ} (ha : C.a = C'.a)
    (hb : C.b = C'.b) : startOk S C b keep q = startOk S C' b keep q := by
  simp only [startOk,ha,hb]

/-- Kept sums that are not negative may replace zero, since no lower bill is negative. -/
theorem BillRange.keep [DecidableEq κ] {bud w : κ → ℤ} {T : RunTable} {D : BillTable}
    (h : BillRange L bud w { T with keep := fun _ ↦ 0 } D a n) (nn : ∀ x ∈ L, 0 ≤ T.keep x.1) :
    BillRange L bud w T D a n := by
  intro j x lo hi hx
  obtain ⟨u,v,s⟩ := h j x lo hi hx
  refine ⟨u,v,?_⟩
  have k := nn x (List.mem_of_getElem? hx)
  change 0 ≤ (0 : ℤ)+D.lo x.1 at s
  omega

end Names

end
end Domino.Motif.Bind.BillTest

namespace Domino.Motif.Bind.Assembly
open Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Copy Rule BillTest
noncomputable section
variable {ps : List (Code × Mark)} {S lo hi n u v : ℕ} {F : Ticks.Frame} {cell : ℕ → Ticks.Cell}
  (law : F.Law ps) (h : Ticks.RangeLaw S lo hi F cell 0 n u v) (seed : Fin (sourceCodes ps).length)

theorem store_length : (picksOf (Ticks.sheetOf law h)).length = n :=
  (picksOf_length _).trans (Ticks.sheet_length law h)

/-- Label, budget and source of a pick are those of the stored copy. -/
theorem store_pick {j : ℕ} {x : Code × Option (Fin (Ticks.sheetOf law h).rows.length)}
    (hx : (picksOf (Ticks.sheetOf law h))[j]? = some x) : x.1 = (cell j).label ∧
      budgetOf (Ticks.sheetOf law h) seed x.2 = ((cell j).budget : ℤ) ∧
      placeOf (Ticks.sheetOf law h) seed x.2 = (cell j).source := by
  have hj : j < (Ticks.sheetOf law h).rows.length := by
    have := (List.getElem?_eq_some_iff.mp hx).1
    rwa [picksOf_length] at this
  rw [picksOf_get _ j hj,Option.some.injEq] at hx
  subst hx
  have r := Ticks.sheet_row law h ⟨j,hj⟩
  have b := Ticks.budget_row law h seed ⟨j,hj⟩
  have s := Ticks.source_row law h seed ⟨j,hj⟩
  simp only [Nat.zero_add] at r b s
  exact ⟨congrArg Copy.Line.label r,b,s⟩

theorem store_label {j : ℕ} {x : Code × Option (Fin (Ticks.sheetOf law h).rows.length)}
    (hx : (picksOf (Ticks.sheetOf law h))[j]? = some x) : x.1 = (cell j).label := by
  have hj : j < (Ticks.sheetOf law h).rows.length := by
    have := (List.getElem?_eq_some_iff.mp hx).1
    rwa [picksOf_length] at this
  rw [picksOf_get _ j hj,Option.some.injEq] at hx
  subst hx
  have r := Ticks.sheet_row law h ⟨j,hj⟩
  simp only [Nat.zero_add] at r
  exact congrArg Copy.Line.label r
/-- Every pick of a sheet built from the checked rows ends with its own length. -/
theorem store_ends : Ends (picksOf (Ticks.sheetOf law h)) := by
  intro x hx
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hx
  have lt := (List.getElem?_eq_some_iff.mp hj).1
  rw [store_length] at lt
  rw [store_label law h hj]
  obtain ⟨_,_,_,_,_,_,⟨_,whole⟩,_⟩ := Ticks.core_parts (Ticks.cellOk_core (h.ok j (Nat.zero_le j) (by omega)))
  obtain ⟨_,_,last⟩ := Ticks.upTo_law whole
  rwa [Nat.add_sub_cancel_left] at last

variable {depth : ℕ} (deep : n ≤ 2^depth) {rows : ℕ → Option BillRow}
-- At sufficient search depth, the stored table indexes each pick of the sheet by its row number.
include deep in
theorem store_places : Places (Ticks.tableOf cell 0 n depth) (picksOf (Ticks.sheetOf law h)) :=
  sheet_places _ (Ticks.found_row law h deep)

include deep in
/-- Any run table that agrees with the rows. -/
theorem store_cuts (named : Named (Ticks.tableOf cell 0 n depth) cell rows 0 n) {T : RunTable}
    (agrees : Agrees T cell rows n) :
    CutRange (Ticks.tableOf cell 0 n depth) (picksOf (Ticks.sheetOf law h)) { T with keep := fun _ ↦ 0 }
      (budgetOf (Ticks.sheetOf law h) seed) (placeOf (Ticks.sheetOf law h) seed) rows 0 n := by
  intro j lo hi
  have len := store_length law h
  have hj : j < (picksOf (Ticks.sheetOf law h)).length := by omega
  have hx := List.getElem?_eq_getElem hj
  obtain ⟨l,b,s⟩ := store_pick law h seed hx
  obtain ⟨r,hr,rb,rs,rk,ne,all,laws⟩ := name_row (store_places law h deep) (store_ends law h)
    (named j lo hi)
  refine ⟨_,r,hx,hr,?_⟩
  refine ⟨by rw [l]; exact ne,rb.trans b.symm,rs.trans s.symm,rk,by rw [l]; exact all,fun c hc ↦ ?_⟩
  obtain ⟨x,y⟩ := agrees j r (by omega) hr c hc
  exact ⟨by rw [l]; exact x,by rw [l]; exact y,by rw [l]; exact laws c hc⟩

include law h deep in
/-- The run table of the stored rows. -/
theorem store_agrees (named : Named (Ticks.tableOf cell 0 n depth) cell rows 0 n) (keep : Code → ℤ) :
    Agrees (runsOf (Ticks.tableOf cell 0 n depth) rows keep) cell rows n := by
  have len := store_length law h
  have a := runsOf_agrees (store_places law h deep) (store_ends law h) (fun _ _ hx ↦ store_label law h hx)
    (by rwa [len]) keep
  rwa [len] at a

include law h deep in
/-- With `Holds`, the bills of row `j` are the two form reads of its stored word. -/
theorem store_read {D : SiteData ps.length} {bills fees : ℕ → Option ℕ} {z0 : ℕ} {a : Fin 80}
    (holds : Holds (Ticks.tableOf cell 0 n depth) ((lanesOf bills fees z0).site a) D)
    {j z : ℕ} (hj : j < n) (hz : bills j = some z) :
    D.bills.lo (cell j).label = PackedSite.Form.read a (SiteWords.low z) ∧
      D.bills.hi (cell j).label = PackedSite.Form.read a (SiteWords.high z) := by
  have hx := List.getElem?_eq_getElem (l := picksOf (Ticks.sheetOf law h)) (i := j) (by rwa [store_length])
  have l := store_label law h hx
  have find := (store_places law h deep).find_row hx
  have ne : (cell j).label ≠ [] := by
    intro e
    have t := store_ends law h _ (List.mem_of_getElem? hx)
    rw [l,e] at t
    simp at t
  rw [l] at find
  exact ⟨holds.bills.lo _ _ _ ne find (by rw [site_lo,hz]; rfl),
    holds.bills.hi _ _ _ ne find (by rw [site_hi,hz]; rfl)⟩

include deep in
/-- **The premise `bills` of `finite80_of_parts` for a store of rows**, at all eighty sites. The two tests are
joined from pages. Kept sums on picks must be nonnegative, and the empty-code sum enters each start test. -/
theorem store_bills (named : Named (Ticks.tableOf cell 0 n depth) cell rows 0 n) {W : BillLanes}
    (paid : Paid W rows 0 n) {T : RunTable} (agrees : Agrees T cell rows n)
    (nn : ∀ x ∈ picksOf (Ticks.sheetOf law h), 0 ≤ T.keep x.1) {D : Fin 80 → SiteData ps.length}
    (holds : ∀ a, Holds (Ticks.tableOf cell 0 n depth) (W.site a) (D a))
    (start : ∀ a, startOk (W.site a) (D a).chain (budgetOf (Ticks.sheetOf law h) seed none) (T.keep [])
      (placeOf (Ticks.sheetOf law h) seed none) = true) :
    ∀ a, BillLaw (picksOf (Ticks.sheetOf law h)) none (budgetOf (Ticks.sheetOf law h) seed)
      (fun t ↦ (D a).discount (home (sourceOf (Ticks.sheetOf law h) seed t))) T (D a).chain (D a).bills := by
  refine sheet_laws _ seed (t := Ticks.tableOf cell 0 n depth) (cols := fun a ↦ W.site a) (n := n) holds start
    (fun a ↦ ?_) (Ticks.sheet_length law h).le
  refine BillRange.keep ?_ nn
  intro j x lo hi hx
  obtain ⟨y,r,hy,hr,row⟩ := store_cuts law h seed deep named agrees j lo hi
  obtain ⟨r',hr',pays⟩ := paid j lo hi
  obtain rfl := Option.some.inj (hx.symm.trans hy)
  obtain rfl := Option.some.inj (hr.symm.trans hr')
  exact r.paid_sound (store_places law h deep) (holds a).bills (fun _ _ e ↦ (holds a).discount _ _ e) hx row
    (r.paidLanes_sound pays a)

end
end Domino.Motif.Bind.Assembly
