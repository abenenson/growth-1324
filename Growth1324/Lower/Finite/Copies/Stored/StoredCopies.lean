module

public import Growth1324.Lower.Check.AssembledRecord

/-! # Stored rows of scaled copies with whole budgets

`finite80_of_parts` reads a sheet of copies and the budgets `budgetOf`: source budget times stored factor,
rounded down. Here a row is five stored numbers: the key of its label, the index of its source, the place of its
cut list, its factor and its budget. One Boolean test for each row replays the deletions and the budget.

* A cut list is stored once and numbers each gap in the code at hand. Its row in the bank also has the
  original numbers, and the bank is tested once.
* The row test rejects a missing source or cut list. The conversion `line` defaults missing cuts to `[]`.
* A range of rows also has bounds for its keys, and its keys increase. Adjacent ranges join without a look at
  the rows, and distinct labels follow. No two labels are compared.

`sheetOf` is the sheet of a range. See "Premises of `finite80_of_parts`" for the corresponding tests. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.Bind.Ticks
open Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Copy
open Rule (codeKey rawKey PickTable)
open Assembly (sourceCodes home markOf sourceOf markAt budgetOf numbered)

/-! ## Stored numbers -/

/-- The digits of a key in radix 32, below its leading one. -/
def unkey : ℕ → ℕ → Code → Code
  | 0, _, l => l
  | n+1, x, l => bif Nat.ble x 1 then l else unkey n (x/32) (x%32::l)

/-- One stored row. -/
structure Cell where
  key : ℕ
  source : ℕ
  cut : ℕ
  tick : ℕ
  budget : ℕ

/-- Rows of 256 bits: key 96, source 16, cut list 16, factor 64, budget 64. -/
def cellAt (w i : ℕ) : Cell :=
  ⟨w >>> (256*i) % 2^96,w >>> (256*i+96) % 2^16,w >>> (256*i+112) % 2^16,w >>> (256*i+128) % 2^64,
    w >>> (256*i+192) % 2^64⟩

def Cell.label (c : Cell) : Code := unkey 19 c.key []

/-- Marks of 256 bits: key 96, budget 64, both coordinates 48 with offset `2^47`. -/
def markCell (w i : ℕ) : Code × Mark :=
  (unkey 19 (w >>> (256*i) % 2^96) [],⟨w >>> (256*i+96) % 2^64,
    (w >>> (256*i+160) % 2^48 : ℕ) - 2^47,(w >>> (256*i+208) % 2^48 : ℕ) - 2^47⟩)

/-- The menu of the sources that a word stores. -/
def marksOf (w n : ℕ) : List (Code × Mark) := (List.range n).map (markCell w)

/-- Code and budget of one source. Outside the `n` stored marks there is none. -/
def sourceAt (w n i : ℕ) : Option (Code × ℕ) :=
  bif Nat.blt i n then some (unkey 19 (w >>> (256*i) % 2^96) [],w >>> (256*i+96) % 2^64) else none

/-- Cut lists, each beside the same deletions in the original numbers. The index is read from its last bit. -/
inductive Bank where
  | tip
  | one (cuts order : List ℕ)
  | two (even odd : Bank)

namespace Bank

def get : Bank → ℕ → Option (List ℕ × List ℕ)
  | tip, _ => none
  | one a b, i => bif Nat.beq i 0 then some (a,b) else none
  | two a b, i => bif Nat.beq (i%2) 0 then a.get (i/2) else b.get (i/2)

/-- Each list deletes different gaps, and its two numberings agree. -/
def ok : Bank → Bool
  | tip => true
  | one a b => decide (b.Nodup) && decide (current [] b = a)
  | two a b => a.ok && b.ok

theorem ok_get : ∀ {t : Bank} {i : ℕ} {a b : List ℕ}, t.ok = true → t.get i = some (a,b) →
    b.Nodup ∧ current [] b = a
  | tip, _, _, _, _, h => by simp [get] at h
  | one x y, i, a, b, ok, h => by
    rw [Bank.ok,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
    rw [get] at h
    cases e : Nat.beq i 0 with
    | false => simp [e] at h
    | true =>
      simp only [e,Bool.cond_true,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ok
  | two x y, i, a, b, ok, h => by
    rw [Bank.ok,Bool.and_eq_true] at ok
    rw [get] at h
    cases e : Nat.beq (i%2) 0 with
    | false => rw [e] at h; exact ok_get ok.2 h
    | true => rw [e] at h; exact ok_get ok.1 h

end Bank

/-- What the rows read. `skips` are the keys of labels with a source that are left unpaid. -/
structure Frame where
  source : ℕ → Option (Code × ℕ)
  cuts : ℕ → Option (List ℕ × List ℕ)
  skips : List ℕ

/-- The reads agree with the menu of sources, and the cut lists are good. -/
structure Frame.Law (F : Frame) (ps : List (Code × Mark)) : Prop where
  source : ∀ {i d b}, F.source i = some (d,b) → ∃ m, ps[i]? = some (d,m) ∧ m.budget = b
  cuts : ∀ {i a b}, F.cuts i = some (a,b) → b.Nodup ∧ current [] b = a

theorem sourceAt_law {w n i : ℕ} {d : Code} {b : ℕ} (h : sourceAt w n i = some (d,b)) :
    ∃ m, (marksOf w n)[i]? = some (d,m) ∧ m.budget = b := by
  rw [sourceAt] at h
  cases e : Nat.blt i n with
  | false => simp [e] at h
  | true =>
    simp only [e,Bool.cond_true,Option.some.injEq,Prod.mk.injEq] at h
    refine ⟨(markCell w i).2,?_,h.2⟩
    rw [marksOf,List.getElem?_map,List.getElem?_range (Nat.blt_eq.mp e),← h.1]
    rfl

/-- The frame of a stored menu. -/
theorem frame_law {w n : ℕ} {t : Bank} {skips : List ℕ} (ok : t.ok = true) :
    (Frame.mk (sourceAt w n) t.get skips).Law (marksOf w n) := ⟨sourceAt_law,Bank.ok_get ok⟩

/-! ## Linear forms of the tests -/

/-- Entry number `k` on is at most its place, and the last one is equal to it. -/
def upTo : ℕ → Code → Bool
  | _, [] => false
  | k, [x] => Nat.beq x k
  | k, x::y::l => Nat.ble x k && upTo (k+1) (y::l)

theorem upTo_law : ∀ {p : Code} {k : ℕ}, upTo k p = true →
    clip p k = p ∧ p ≠ [] ∧ p[p.length-1]? = some (k+p.length-1)
  | [], _, h => by simp [upTo] at h
  | [x], k, h => by
    rw [upTo,Nat.beq_eq] at h
    subst h
    simp [clip]
  | x::y::l, k, h => by
    rw [upTo,Bool.and_eq_true,Nat.ble_eq] at h
    obtain ⟨a,_,b⟩ := upTo_law h.2
    refine ⟨by rw [clip,a,min_eq_left h.1],List.cons_ne_nil _ _,?_⟩
    simp only [List.length_cons,Nat.add_sub_cancel] at b ⊢
    rw [List.getElem?_cons_succ,b]
    congr 1
    omega

theorem upTo_whole {p : Code} (h : upTo 1 p = true) : p ≠ [] ∧ Whole p := by
  obtain ⟨a,ne,b⟩ := upTo_law h
  have pos := List.length_pos_iff.mpr ne
  refine ⟨ne,a,?_⟩
  rw [width,ite_eq_right (by simpa using ne),b]
  exact (Nat.add_sub_cancel_left 1 p.length)

/-- Equal length, and no entry above. -/
def below : Code → Code → Bool
  | [], [] => true
  | x::a, y::b => Nat.ble x y && below a b
  | [], _::_ => false
  | _::_, [] => false

theorem below_get : ∀ {a b : Code}, below a b = true →
    a.length = b.length ∧ ∀ j : ℕ, a[j]?.getD 0 ≤ b[j]?.getD 0
  | [], [], _ => ⟨rfl,fun _ ↦ le_rfl⟩
  | x::a, y::b, h => by
    rw [below,Bool.and_eq_true,Nat.ble_eq] at h
    obtain ⟨len,le⟩ := below_get h.2
    refine ⟨congrArg (·+1) len,fun j ↦ ?_⟩
    cases j with
    | zero => exact h.1
    | succ j => exact le j
  | [], _::_, h => by simp [below] at h
  | _::_, [], h => by simp [below] at h

theorem below_width {a b : Code} (h : below a b = true) :
    a.length = b.length ∧ ∀ j ≤ a.length, width a j ≤ width b j := by
  refine ⟨(below_get h).1,fun j _ ↦ ?_⟩
  cases j with
  | zero => exact le_rfl
  | succ j => exact (below_get h).2 j

/-- The entries left when gap `k` goes, from the new place `i` on, with their new barriers. -/
def close (k : ℕ) : ℕ → Code → Code
  | _, [] => []
  | i, x::l =>
    (bif Nat.blt i k then i-(bif Nat.ble (i-x) k then i-x else i-x-1)
      else i-(bif Nat.ble (i+1-x) k then i+1-x else i+1-x-1)) :: close k (i+1) l

def cutOne (k : ℕ) (p : Code) : Code := close k 1 (p.eraseIdx (k-1))

theorem close_get (k : ℕ) : ∀ (l : Code) (i j : ℕ),
    (close k i l)[j]? = l[j]?.map fun x ↦ i+j - back k (skip k (i+j) - x)
  | [], _, _ => rfl
  | x::l, i, 0 => by
    simp only [close,List.getElem?_cons_zero,Option.map_some,Nat.add_zero,Option.some.injEq,skip,back]
    by_cases a : i < k
    · rw [Nat.blt_eq.mpr a,Bool.cond_true,ite_eq_left a]
      by_cases b : i-x ≤ k
      · rw [Nat.ble_eq.mpr b,Bool.cond_true,ite_eq_left b]
      · rw [Bool.eq_false_iff.mpr fun e ↦ b (Nat.ble_eq.mp e),Bool.cond_false,ite_eq_right b]
    · rw [Bool.eq_false_iff.mpr fun e ↦ a (Nat.blt_eq.mp e),Bool.cond_false,ite_eq_right a]
      by_cases b : i+1-x ≤ k
      · rw [Nat.ble_eq.mpr b,Bool.cond_true,ite_eq_left b]
      · rw [Bool.eq_false_iff.mpr fun e ↦ b (Nat.ble_eq.mp e),Bool.cond_false,ite_eq_right b]
  | x::l, i, j+1 => by
    rw [close,List.getElem?_cons_succ,List.getElem?_cons_succ,close_get k l (i+1) j,
      show i+1+j = i+(j+1) by omega]

/-- One deletion in one pass. -/
theorem cutOne_eq {k : ℕ} {p : Code} (first : 0 < k) (inner : k < p.length) : cutOne k p = erase k p := by
  refine List.ext_getElem? fun j ↦ ?_
  rw [cutOne,close_get,List.getElem?_eraseIdx,erase,List.getElem?_map]
  by_cases top : j < p.length-1
  · rw [List.getElem?_range top,Option.map_some]
    by_cases a : j < k-1
    · rw [ite_eq_left a,List.getElem?_eq_getElem (show j < p.length by omega),Option.map_some,
        show skip k (j+1) = j+1 from ite_eq_left (by omega),Nat.add_comm 1 j]
      simp [width,skip,show j+1 < k by omega,List.getElem?_eq_getElem (show j < p.length by omega)]
    · rw [ite_eq_right a,List.getElem?_eq_getElem (show j+1 < p.length by omega),Option.map_some,Nat.add_comm 1 j]
      simp [width,skip,show ¬j+1 < k by omega,List.getElem?_eq_getElem (show j+1 < p.length by omega)]
  · rw [List.getElem?_eq_none (l := List.range (p.length-1)) (by rw [List.length_range]; omega)]
    split
    · omega
    · rw [List.getElem?_eq_none (by omega)]
      rfl

/-- Replay the deletions and check final factor `t` and `below d p` for the remaining code `p`. -/
def replay (S lo hi : ℕ) (d : Code) (t : ℕ) : ℕ → Code → List ℕ → Bool
  | x, p, [] => Nat.beq x t && below d p
  | x, p, k::ks => replay S lo hi d t (x*(bif Nat.ble 1 (width p (k+1)) then hi else lo)/S) (cutOne k p) ks

theorem replay_law {S lo hi t : ℕ} {d : Code} : ∀ {ks : List ℕ} {x : ℕ} {p : Code}, inner p ks = true →
    replay S lo hi d t x p ks = true → floors S lo hi x p ks = t ∧ below d (erases p ks) = true
  | [], _, _, _, h => by rwa [replay,Bool.and_eq_true,Nat.beq_eq] at h
  | k::ks, x, p, ok, h => by
    rw [inner,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [replay,cutOne_eq ok.1.1 ok.1.2] at h
    have step : (bif Nat.ble 1 (width p (k+1)) then hi else lo) = if 1 ≤ width p (k+1) then hi else lo := by
      by_cases a : 1 ≤ width p (k+1)
      · rw [Nat.ble_eq.mpr a,Bool.cond_true,ite_eq_left a]
      · rw [Bool.eq_false_iff.mpr fun e ↦ a (Nat.ble_eq.mp e),Bool.cond_false,ite_eq_right a]
    rw [step] at h
    rw [floors,erases]
    exact replay_law ok.2 h

/-! ## The test of one row -/

section Row
variable (S lo hi : ℕ) (F : Frame) (c : Cell)

/-- Everything but the ledger. The label has this key and is complete, the source is there and is not empty,
the cuts are present with interior original indices, the replay checks the factor and source below the remainder, and the budget
is the product rounded down and positive. -/
def core : Bool :=
  match F.cuts c.cut, F.source c.source with
  | some (ks,os), some (d,b) =>
    ((codeKey c.label == some c.key) && upTo 1 c.label) &&
      ((os.all fun k ↦ Nat.blt 0 k && Nat.blt k c.label.length) &&
        ((Nat.blt 0 d.length && replay S lo hi d c.tick S c.label ks) &&
          (Nat.beq (b*c.tick/S) c.budget && Nat.blt 0 c.budget)))
  | _, _ => false

/-- A paid row. A skipped label is refused. -/
def cellOk : Bool := core S lo hi F c && F.skips.all fun x ↦ !Nat.beq x c.key

/-- A row with source, cuts, factor and budget whose label is on the list of the skipped ones. -/
def skipOk : Bool := core S lo hi F c && F.skips.any fun x ↦ Nat.beq x c.key

/-- A label without a source. Nothing may be stored for it. -/
def noneOk : Bool :=
  ((codeKey c.label == some c.key) && upTo 1 c.label) &&
    ((Nat.beq c.source 65535 && Nat.beq c.cut 65535) && (Nat.beq c.tick 0 && Nat.beq c.budget 0))

/-- The seed: empty label, empty source, factor one, and the source budget itself. -/
def seedOk : Bool :=
  match F.source c.source with
  | some (d,b) => (Nat.beq c.key 1 && Nat.beq d.length 0) &&
      ((Nat.beq c.cut 0 && Nat.beq c.tick S) && (Nat.beq b c.budget && Nat.blt 0 c.budget))
  | none => false

/-- The row as a line of a sheet. The mask is computed. -/
def line : Line :=
  let os := ((F.cuts c.cut).map Prod.snd).getD []
  ⟨c.label,c.source,os,names c.label (current [] os),c.tick⟩

end Row

section Sound
variable {S lo hi : ℕ} {F : Frame} {c : Cell} {ps : List (Code × Mark)}

theorem core_parts (h : core S lo hi F c = true) : ∃ ks os d b, F.cuts c.cut = some (ks,os) ∧
    F.source c.source = some (d,b) ∧ (codeKey c.label = some c.key ∧ upTo 1 c.label = true) ∧
    (∀ k ∈ os, 0 < k ∧ k < c.label.length) ∧
    (0 < d.length ∧ replay S lo hi d c.tick S c.label ks = true) ∧
    b*c.tick/S = c.budget ∧ 0 < c.budget := by
  unfold core at h
  split at h
  · rename_i ks os d b hk hs
    simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true,Nat.blt_eq,Nat.beq_eq] at h
    exact ⟨ks,os,d,b,hk,hs,h.1,h.2.1,h.2.2.1,h.2.2.2⟩
  · exact absurd h Bool.false_ne_true

/-- With a valid frame, a passing row gives a good line of the sheet. -/
theorem core_good (law : F.Law ps) (h : core S lo hi F c = true) :
    (line F c).Good S lo hi (sourceCodes ps) := by
  obtain ⟨ks,os,d,b,hk,hs,⟨_,whole⟩,inside,⟨pos,run⟩,_⟩ := core_parts h
  obtain ⟨once,same⟩ := law.cuts hk
  obtain ⟨m,at_i,_⟩ := law.source hs
  have e : line F c = ⟨c.label,c.source,os,names c.label (current [] os),c.tick⟩ := by
    rw [line,hk]
    rfl
  have code : (sourceCodes ps).getD c.source [] = d := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_map,at_i]
    rfl
  rw [← same] at run
  obtain ⟨tick,serve⟩ := replay_law (inner_of_order once inside) run
  obtain ⟨len,le⟩ := below_width serve
  rw [e]
  refine ⟨upTo_whole whole,⟨once,inside⟩,rfl,?_,tick⟩
  change (sourceCodes ps).getD c.source [] ≠ [] ∧
    ((sourceCodes ps).getD c.source []).length = (erases c.label (current [] os)).length ∧
    ∀ j ≤ ((sourceCodes ps).getD c.source []).length,
      width ((sourceCodes ps).getD c.source []) j ≤ width (erases c.label (current [] os)) j
  rw [code]
  exact ⟨List.length_pos_iff.mp pos,len,le⟩

theorem cellOk_core (h : cellOk S lo hi F c = true) : core S lo hi F c = true :=
  (Bool.and_eq_true _ _ ▸ h).1

/-- A skipped label has no paid row. -/
theorem cellOk_paid (h : cellOk S lo hi F c = true) : c.key ∉ F.skips := by
  rw [cellOk,Bool.and_eq_true,List.all_eq_true] at h
  intro hc
  have := h.2 _ hc
  rw [Bool.not_eq_true',← Bool.not_eq_true,Nat.beq_eq] at this
  exact this rfl

theorem core_key (h : core S lo hi F c = true) : codeKey c.label = some c.key := by
  obtain ⟨_,_,_,_,_,_,h,_⟩ := core_parts h
  exact h.1

theorem core_pos (h : core S lo hi F c = true) : 0 < c.budget := by
  obtain ⟨_,_,_,_,_,_,_,_,_,h⟩ := core_parts h
  exact h.2

/-- The stored budget is the source budget of the menu times the stored factor, rounded down. -/
theorem core_budget (law : F.Law ps) (h : core S lo hi F c = true) (lt : c.source < ps.length) :
    (ps.get ⟨c.source,lt⟩).2.budget*c.tick/S = c.budget := by
  obtain ⟨_,_,d,b,_,hs,_,_,_,e,_⟩ := core_parts h
  obtain ⟨m,at_i,rfl⟩ := law.source hs
  rw [List.getElem?_eq_getElem lt,Option.some.injEq] at at_i
  rw [List.get_eq_getElem,at_i]
  exact e

end Sound

/-! ## Ranges of rows -/

section Range
variable (S lo hi : ℕ) (F : Frame) (cell : ℕ → Cell)

/-- The rows `a, …, a+m-1` pass. Their keys increase, from `u` on and below `v`. -/
structure RangeLaw (a m u v : ℕ) : Prop where
  ok : ∀ i, a ≤ i → i < a+m → cellOk S lo hi F (cell i) = true
  ends : u ≤ v
  low : ∀ i, a ≤ i → i < a+m → u ≤ (cell i).key
  high : ∀ i, a ≤ i → i < a+m → (cell i).key < v
  up : ∀ i j, a ≤ i → i < j → j < a+m → (cell i).key < (cell j).key

/-- One pass over `n` rows of a word from row `i` on. Each key is compared with the one before it only. -/
def pageOk (w v : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, u => Nat.ble u v
  | n+1, i, u => (Nat.ble u (cellAt w i).key && cellOk S lo hi F (cellAt w i)) &&
      pageOk w v n (i+1) ((cellAt w i).key+1)

/-- Page `k` of a table has its rows in its own word. All pages have the same size. -/
def paged (word : ℕ → ℕ) (size i : ℕ) : Cell := cellAt (word (i/size)) (i%size)

end Range

namespace RangeLaw
variable {S lo hi : ℕ} {F : Frame} {cell : ℕ → Cell} {a m k u v v' w : ℕ}

/-- **Adjacent ranges join.** One comparison of the two bounds keeps the labels distinct. -/
theorem join (l : RangeLaw S lo hi F cell a m u v) (r : RangeLaw S lo hi F cell (a+m) k v' w)
    (gap : v ≤ v') : RangeLaw S lo hi F cell a (m+k) u w where
  ok i lo hi := (Nat.lt_or_ge i (a+m)).elim (l.ok i lo) fun h ↦ r.ok i h (by omega)
  ends := l.ends.trans (gap.trans r.ends)
  low i lo hi := (Nat.lt_or_ge i (a+m)).elim (l.low i lo) fun h ↦
    (l.ends.trans gap).trans (r.low i h (by omega))
  high i lo hi := (Nat.lt_or_ge i (a+m)).elim (fun h ↦ (l.high i lo h).trans_le (gap.trans r.ends))
    fun h ↦ r.high i h (by omega)
  up i j lo ij hi := by
    rcases Nat.lt_or_ge j (a+m) with hj|hj
    · exact l.up i j lo ij hj
    rcases Nat.lt_or_ge i (a+m) with h|h
    · exact ((l.high i lo h).trans_le gap).trans_le (r.low j hj (by omega))
    · exact r.up i j h ij (by omega)

theorem nil (h : u ≤ v) : RangeLaw S lo hi F cell a 0 u v :=
  ⟨fun _ _ _ ↦ by omega,h,fun _ _ _ ↦ by omega,fun _ _ _ ↦ by omega,fun _ _ _ _ _ ↦ by omega⟩

/-- The range read through another reader that has the same rows. -/
theorem congr {cell' : ℕ → Cell} {b : ℕ} (h : RangeLaw S lo hi F cell a m u v)
    (same : ∀ i < m, cell' (b+i) = cell (a+i)) : RangeLaw S lo hi F cell' b m u v := by
  have at' (i : ℕ) (l : b ≤ i) (r : i < b+m) : cell' i = cell (a+(i-b)) := by
    rw [← same (i-b) (by omega),Nat.add_sub_of_le l]
  refine ⟨fun i l r ↦ ?_,h.ends,fun i l r ↦ ?_,fun i l r ↦ ?_,fun i j l ij r ↦ ?_⟩
  · rw [at' i l r]; exact h.ok _ (by omega) (by omega)
  · rw [at' i l r]; exact h.low _ (by omega) (by omega)
  · rw [at' i l r]; exact h.high _ (by omega) (by omega)
  · rw [at' i l (by omega),at' j (by omega) r]; exact h.up _ _ (by omega) (by omega) (by omega)

/-- The test of a page. -/
theorem of_page {word : ℕ} : ∀ {n i u : ℕ}, pageOk S lo hi F word v n i u = true →
    RangeLaw S lo hi F (cellAt word) i n u v
  | 0, _, _, h => nil (Nat.ble_eq.mp h)
  | n+1, i, u, h => by
    rw [pageOk,Bool.and_eq_true,Bool.and_eq_true,Nat.ble_eq] at h
    have rest := of_page h.2
    have one : RangeLaw S lo hi F (cellAt word) i 1 u ((cellAt word i).key+1) := by
      refine ⟨fun j a b ↦ ?_,by omega,fun j a b ↦ ?_,fun j a b ↦ ?_,fun _ _ _ _ _ ↦ by omega⟩ <;>
        obtain rfl : j = i := by omega
      · exact h.1.2
      · exact h.1.1
      · exact Nat.lt_succ_self _
    rw [Nat.add_comm]
    exact one.join rest le_rfl

/-- Page `k` as rows of the whole table. -/
theorem of_paged {word : ℕ → ℕ} {size n : ℕ} (le : n ≤ size)
    (h : pageOk S lo hi F (word k) v n 0 u = true) :
    RangeLaw S lo hi F (paged word size) (size*k) n u v := by
  refine (of_page h).congr fun i hi ↦ ?_
  have pos : 0 < size := by omega
  rw [paged,Nat.mul_add_div pos,Nat.div_eq_of_lt (by omega),Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega),
    Nat.add_zero,Nat.zero_add]

/-- Different rows have different labels. -/
theorem label_ne (h : RangeLaw S lo hi F cell a m u v) {i j : ℕ} (l : a ≤ i) (ij : i < j) (r : j < a+m) :
    (cell i).label ≠ (cell j).label := by
  intro e
  have hi := core_key (cellOk_core (h.ok i l (by omega)))
  rw [e,core_key (cellOk_core (h.ok j (by omega) r)),Option.some.injEq] at hi
  exact absurd (h.up i j l ij r) (by omega)

end RangeLaw

/-! ## The sheet of a range -/

section Sheet
variable {S lo hi : ℕ} {F : Frame} {cell : ℕ → Cell} {a m u v : ℕ} {ps : List (Code × Mark)}
  (law : F.Law ps) (h : RangeLaw S lo hi F cell a m u v)

def linesOf (F : Frame) (cell : ℕ → Cell) (a m : ℕ) : List Line :=
  (List.range m).map fun i ↦ line F (cell (a+i))

/-- The rows of a range as a sheet, in the order of their keys. -/
def sheetOf : Copy.Sheet S lo hi (sourceCodes ps) where
  rows := linesOf F cell a m
  good e he := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    have hi := List.mem_range.mp hi
    exact core_good law (cellOk_core (h.ok _ (Nat.le_add_right _ _) (by omega)))
  labels := by
    rw [linesOf,List.map_map]
    refine List.Nodup.map_on (fun i hi j hj e ↦ ?_) List.nodup_range
    have hi := List.mem_range.mp hi
    have hj := List.mem_range.mp hj
    change (cell (a+i)).label = (cell (a+j)).label at e
    rcases Nat.lt_trichotomy i j with l|l|l
    · exact absurd e (h.label_ne (by omega) (by omega) (by omega))
    · exact l
    · exact absurd e.symm (h.label_ne (by omega) (by omega) (by omega))

theorem sheet_length : (sheetOf law h).rows.length = m := by
  change (linesOf F cell a m).length = m
  rw [linesOf,List.length_map,List.length_range]

theorem sheet_row (i : Fin (sheetOf law h).rows.length) :
    (sheetOf law h).rows[i] = line F (cell (a+i.val)) := by
  change (linesOf F cell a m)[i.val]'_ = _
  simp only [linesOf,List.getElem_map,List.getElem_range]

theorem sheet_ok (i : Fin (sheetOf law h).rows.length) : cellOk S lo hi F (cell (a+i.val)) = true := by
  have := i.isLt.trans_eq (sheet_length law h)
  exact h.ok _ (Nat.le_add_right _ _) (by omega)

/-! ## Premises of `finite80_of_parts` -/

variable (seed : Fin (sourceCodes ps).length)

/-- **The budget that the bills read is the stored one.** -/
theorem budget_row (i : Fin (sheetOf law h).rows.length) :
    budgetOf (sheetOf law h) seed (some i) = ((cell (a+i.val)).budget : ℤ) := by
  have e := sheet_row law h i
  have lt : (cell (a+i.val)).source < ps.length := by
    have := ((sheetOf law h).row_good i).lt
    rw [e] at this
    exact this.trans_eq (List.length_map _)
  have b := core_budget law (cellOk_core (sheet_ok law h i)) lt
  have s : home (sourceOf (sheetOf law h) seed (some i)) = ⟨(cell (a+i.val)).source,lt⟩ :=
    Fin.ext (congrArg Line.source e)
  rw [budgetOf,markAt,markOf,s,e]
  exact congrArg Nat.cast b

/-- A copy reads its source under the stored index. -/
theorem source_row (i : Fin (sheetOf law h).rows.length) :
    (home (sourceOf (sheetOf law h) seed (some i))).val = (cell (a+i.val)).source :=
  congrArg Line.source (sheet_row law h i)

/-- The premise `live` gives positive budget for a row whose label is `[1]`. -/
theorem live_row (i : Fin (sheetOf law h).rows.length) :
    (sheetOf law h).rows[i].label = [1] → 0 < budgetOf (sheetOf law h) seed (some i) := fun _ ↦ by
  rw [budget_row]
  exact Int.natCast_pos.mpr (core_pos (cellOk_core (sheet_ok law h i)))

/-- The pick table that reads the stored keys. -/
def tableOf (cell : ℕ → Cell) (a m depth : ℕ) : PickTable ℕ := ⟨m,depth,fun i ↦ (cell (a+i)).key,id⟩

/-- **The premise `found`**, with no second pass over the rows. -/
theorem found_row {depth : ℕ} (deep : m ≤ 2^depth) :
    (tableOf cell a m depth).pickOk (numbered (sheetOf law h)) = true := by
  have go : ∀ (n i : ℕ) (l : List (Code × ℕ)), i+n = m → l.length = n →
      (∀ j e, l[j]? = some e → codeKey e.1 = some (cell (a+(i+j))).key ∧ e.2 = i+j) →
      (tableOf cell a m depth).rowsOk i l = true := by
    intro n
    induction n with
    | zero =>
      intro i l e len _
      obtain rfl := List.length_eq_zero_iff.mp len
      exact Nat.beq_eq.mpr (show i = m from e)
    | succ n ih =>
      intro i l e len all
      cases l with
      | nil => simp at len
      | cons b l =>
        obtain ⟨k,v⟩ := all 0 b rfl
        rw [Nat.add_zero] at k v
        rw [PickTable.rowsOk]
        simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,Nat.ble_eq,Nat.blt_eq]
        refine ⟨⟨⟨k,v⟩,?_⟩,ih (i+1) l (by omega) (by simpa using len) fun j e hj ↦ ?_⟩
        · change m ≤ i+1 ∨ (cell (a+i)).key < (cell (a+(i+1))).key
          rcases Nat.lt_or_ge (i+1) m with lt|ge
          · exact .inr (h.up _ _ (by omega) (by omega) (by omega))
          · exact .inl ge
        · have := all (j+1) e hj
          rwa [show i+(j+1) = i+1+j by omega] at this
  rw [PickTable.pickOk,Bool.and_eq_true]
  refine ⟨Nat.ble_eq.mpr deep,go m 0 _ (Nat.zero_add m) ?_ fun j e hj ↦ ?_⟩
  · rw [numbered,List.length_map,List.length_finRange,sheet_length]
  · obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hj
    have lt' : j < (sheetOf law h).rows.length := by simpa [numbered] using lt
    simp only [numbered,List.getElem_map,List.getElem_finRange,Fin.val_cast,Nat.zero_add,and_true]
    have r := sheet_row law h ⟨j,lt'⟩
    have k := core_key (cellOk_core (sheet_ok law h ⟨j,lt'⟩))
    have e := congrArg Line.label r
    exact (congrArg codeKey e).trans k

/-- The premises `empty` and `pos`, and the exact budget of the seed. -/
theorem seed_row {c : Cell} (law : F.Law ps) (ok : seedOk S F c = true) (s : Copy.Sheet S lo hi (sourceCodes ps))
    (here : seed.val = c.source) :
    (ps.get (home seed)).1 = [] ∧ 0 < (markOf seed).budget ∧ budgetOf s seed none = (c.budget : ℤ) := by
  unfold seedOk at ok
  split at ok
  · rename_i d b hs
    simp only [Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq] at ok
    obtain ⟨m,at_i,rfl⟩ := law.source hs
    rw [← here,show ps[seed.val]? = some (ps.get (home seed)) from
      List.getElem?_eq_getElem (home seed).isLt,Option.some.injEq] at at_i
    have e : (markOf seed).budget = c.budget := by rw [markOf,at_i]; exact ok.2.2.1
    refine ⟨by rw [at_i]; exact List.length_eq_zero_iff.mp ok.1.2,e ▸ ok.2.2.2,?_⟩
    rw [budgetOf,e]
  · exact absurd ok Bool.false_ne_true

end Sheet

/-! ## The two factors at the target -/

/-- The stored factors at the root, by positivity of the scale and the four inequalities of `Floors.of_check`. -/
theorem real_floors {r : ℝ} (root : SmallRoot Join.grid r) :
    Copy.Floors r (10^16) 11125177934813463 11267831542479283 :=
  .of_check root (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- The premise `factors`. -/
theorem real_factors : Assembly.floorTest (10^16) 11125177934813463 11267831542479283 = true := by
  decide +kernel

end Domino.Motif.Bind.Ticks
