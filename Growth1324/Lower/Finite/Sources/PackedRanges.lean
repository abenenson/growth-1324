module

public import Growth1324.Lower.Check.SiteTables
public import Growth1324.Lower.Finite.Prices.Packing.SharedPages

/-! # Ranges and payments of the sources, from packed columns

A column is a list of pages with 64 fields of 64 bits. A field stands for its word minus 2^63. So no stored
field has the word zero, and a word zero means that nothing is stored there. `rangeRow` and `payRow` check for
nonzero words and only then computes. Without that, a missing exponent and a missing discount would both read as
-2^63, which `PayLaw` can accept for suitable inputs.

The coordinates are tied to the menu once, by `Coords`. After that a site needs no list of codes: its test reads
two shared columns and three of its own. Ranges of pages join.

The field reader is `Domino.Matched.field`. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.Bind.SourceMarks
open Checker (Mark)
open Checker.Direct (Code)

/-! ## Columns -/

abbrev Column := List ℕ

/-- Field `j` of a page. -/
def word (page j : ℕ) : ℕ := Matched.field page 64 j

/-- The signed value of a word: the word minus 2^63. -/
def value (w : ℕ) : ℤ := Int.subNatNat w 9223372036854775808

namespace Column

def page (c : Column) (p : ℕ) : ℕ := List.getD c p 0
def raw (c : Column) (i : ℕ) : ℕ := word (c.page (i/64)) (i%64)
def get (c : Column) (i : ℕ) : ℤ := value (c.raw i)

/-- The fields 0 to n-1 are stored. -/
def Present (c : Column) (n : ℕ) : Prop := ∀ i < n, c.raw i ≠ 0

theorem raw_page (c : Column) (p : ℕ) {j : ℕ} (hj : j < 64) : c.raw (64*p+j) = word (c.page p) j := by
  rw [raw,show (64*p+j)/64 = p by omega,show (64*p+j)%64 = j by omega]

/-- There are just as many pages as `n` fields need, no page is longer than 64 fields, and no bit lies beyond
the last field. -/
def exact (c : Column) (n : ℕ) : Bool :=
  Nat.beq (List.length c) ((n+63)/64) && List.all c (fun p ↦ Nat.beq (Nat.shiftRight p 4096) 0) &&
    Nat.beq (Nat.shiftRight (c.page (n/64)) (64*(n%64))) 0

end Column

/-! ## Loops over pages -/

/-- `f p j` for the fields of the pages `P` to `P+q-1`, as far as they lie below `n`. -/
def pages (n P q : ℕ) (f : ℕ → ℕ → Bool) : Bool :=
  (List.range q).all fun t ↦ (List.range 64).all fun j ↦ Nat.ble n (64*(P+t)+j) || f (P+t) j

theorem pages_get {n P q : ℕ} {f : ℕ → ℕ → Bool} (h : pages n P q f = true) {i : ℕ} (hi : i < n)
    (lo : 64*P ≤ i) (up : i < 64*(P+q)) : f (i/64) (i%64) = true := by
  have a := List.all_eq_true.mp h (i/64-P) (List.mem_range.mpr (by omega))
  have b := List.all_eq_true.mp a (i%64) (List.mem_range.mpr (by omega))
  rw [show P+(i/64-P) = i/64 by omega,show 64*(i/64)+i%64 = i by omega,Bool.or_eq_true] at b
  exact b.resolve_left fun c ↦ absurd (Nat.le_of_ble_eq_true c) (by omega)

/-- The words of a column are stored. -/
def stored (c : Column) (n : ℕ) : Bool :=
  c.exact n && pages n 0 ((n+63)/64) fun p j ↦ Nat.ble 1 (word (c.page p) j)

theorem present_of {c : Column} {n : ℕ} (h : stored c n = true) : c.Present n := fun i hi ↦ by
  have b := pages_get (Bool.and_eq_true_iff.mp h).2 hi (by omega) (by omega)
  exact Nat.one_le_iff_ne_zero.mp (Nat.le_of_ble_eq_true b)

/-! ## Coordinates of the menu -/

section Menu
variable {ps : List (Code × Mark)} {X Y : Column}

/-- The two columns hold the coordinates of the menu, in its order. -/
def Coords (ps : List (Code × Mark)) (X Y : Column) : Prop :=
  ∀ i : Fin ps.length, (ps.get i).2.x = X.get i ∧ (ps.get i).2.y = Y.get i

/-- One walk along a menu that is given as a list. -/
def coordsFrom (X Y : Column) : ℕ → List (Code × Mark) → Bool
  | _, [] => true
  | i, p :: ps => decide (p.2.x = X.get i) && decide (p.2.y = Y.get i) && coordsFrom X Y (i+1) ps

theorem coords_from {i : ℕ} (h : coordsFrom X Y i ps = true) (j : Fin ps.length) :
    (ps.get j).2.x = X.get (i+j) ∧ (ps.get j).2.y = Y.get (i+j) := by
  induction ps generalizing i with
  | nil => exact j.elim0
  | cons p ps ih =>
    rw [coordsFrom,Bool.and_eq_true,Bool.and_eq_true] at h
    rcases j with ⟨_|j,hj⟩
    · exact ⟨of_decide_eq_true h.1.1,of_decide_eq_true h.1.2⟩
    have t := ih h.2 ⟨j,Nat.lt_of_succ_lt_succ hj⟩
    rwa [show i+1+j = i+(j+1) by omega] at t

theorem coords_of (h : coordsFrom X Y 0 ps = true) : Coords ps X Y := fun j ↦ by
  simpa only [Nat.zero_add] using coords_from h j

/-- A menu that is itself read from columns has these coordinates by definition. -/
def packed (code : ℕ → Code) (budget : ℕ → ℕ) (X Y : Column) (n : ℕ) : List (Code × Mark) :=
  (List.range n).map fun i ↦ (code i,⟨budget i,X.get i,Y.get i⟩)

theorem packed_length (code : ℕ → Code) (budget : ℕ → ℕ) (X Y : Column) (n : ℕ) :
    (packed code budget X Y n).length = n := by
  rw [packed,List.length_map,List.length_range]

theorem packed_get (code : ℕ → Code) (budget : ℕ → ℕ) (X Y : Column) (n : ℕ)
    (i : Fin (packed code budget X Y n).length) :
    (packed code budget X Y n).get i = (code i,⟨budget i,X.get i,Y.get i⟩) := by
  obtain ⟨i,hi⟩ := i
  let f (i : ℕ) : Code × Mark := (code i,⟨budget i,X.get i,Y.get i⟩)
  have h : i < ((List.range n).map f).length := hi
  have e : ((List.range n).map f)[i]'h = f i := by rw [List.getElem_map,List.getElem_range]
  exact e

theorem packed_coords (code : ℕ → Code) (budget : ℕ → ℕ) (X Y : Column) (n : ℕ) :
    Coords (packed code budget X Y n) X Y := fun i ↦ by
  rw [packed_get]
  exact ⟨rfl,rfl⟩

/-! ## Ranges -/

/-- Two stored words give a point inside the range of the scores. -/
def rangeRow (x y : ℕ) : Bool :=
  Nat.ble 1 x && Nat.ble 1 y && decide (RangeLaw (value x) (value y))

def rangePages (n P q : ℕ) (X Y : Column) : Bool :=
  pages n P q fun p j ↦ rangeRow (word (X.page p) j) (word (Y.page p) j)

/-- The rows `64*P` up to `64*(P+q)`, of those that exist. -/
def Inside (ps : List (Code × Mark)) (P q : ℕ) : Prop :=
  ∀ i : Fin ps.length, 64*P ≤ i.val → i.val < 64*(P+q) → RangeLaw (ps.get i).2.x (ps.get i).2.y

theorem inside_of {n P q : ℕ} (size : ps.length ≤ n) (c : Coords ps X Y)
    (h : rangePages n P q X Y = true) : Inside ps P q := fun i lo up ↦ by
  have t := pages_get h (i.2.trans_le size) lo up
  rw [rangeRow,Bool.and_eq_true] at t
  rw [(c i).1,(c i).2]
  exact of_decide_eq_true t.2

theorem Inside.join {P q s : ℕ} (u : Inside ps P q) (v : Inside ps (P+q) s) : Inside ps P (q+s) :=
  fun i lo up ↦ (Nat.lt_or_ge i.val (64*(P+q))).elim (u i lo) fun h ↦ v i h (by omega)

/-- The premise `inside` of `finite80_of_parts`. -/
theorem Inside.all {q : ℕ} (u : Inside ps 0 q) (size : ps.length ≤ 64*q) (i : Fin ps.length) :
    RangeLaw (ps.get i).2.x (ps.get i).2.y := u i (by omega) (by have := i.2; omega)

end Menu

/-! ## Payments -/

/-- `climb` on natural numbers, where the kernel multiplies and divides directly. -/
def rise (E : ℕ) : ℕ → ℕ → ℕ
  | 0, u => u
  | k+1, u => rise E k (Nat.div (Nat.mul u u) E)

theorem climb_rise (E k u : ℕ) : climb (E:ℤ) k u = rise E k u := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    rw [climb,rise,← ih]
    rfl

def deepN : ℕ := 10^30

theorem deep_nat : deep = (deepN : ℤ) := by norm_num [deep,deepN]

/-- `PayLaw` with its last part on natural numbers. -/
def payTest (k : ℕ) (Y v e w : ℤ) : Bool :=
  decide (-7500 ≤ v ∧ v ≤ 12500) && decide (ExpoLaw Y v e) && decide (0 ≤ begin30 k e) &&
    decide (w*deep ≤ (rise deepN k (begin30 k e).toNat : ℤ)*10^16)

/-- The test refuses exactly what `PayLaw` refuses. -/
theorem payTest_iff {k : ℕ} {Y v e w : ℤ} : payTest k Y v e w = true ↔ PayLaw k Y v e w := by
  have same (nn : 0 ≤ begin30 k e) :
      climb deep k (begin30 k e) = (rise deepN k (begin30 k e).toNat : ℤ) := by
    rw [← climb_rise,Int.toNat_of_nonneg nn,deep_nat]
  rw [payTest,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,
    decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨box,ex⟩,nn⟩,d⟩
    exact ⟨box,ex,nn,by rw [same nn]; exact d⟩
  · rintro ⟨box,ex,nn,d⟩
    exact ⟨⟨⟨box,ex⟩,nn⟩,by rw [← same nn]; exact d⟩

/-- Five stored words pay at site `a`. -/
def payRow (k : ℕ) (a : Fin 80) (x y v e w : ℕ) : Bool :=
  Nat.ble 1 x && Nat.ble 1 y && Nat.ble 1 v && Nat.ble 1 e && Nat.ble 1 w &&
    payTest k (shift (value x) (value y) a) (value v) (value e) (value w)

def payPages (n P q k : ℕ) (a : Fin 80) (X Y V E W : Column) : Bool :=
  pages n P q fun p j ↦ payRow k a (word (X.page p) j) (word (Y.page p) j) (word (V.page p) j)
    (word (E.page p) j) (word (W.page p) j)

section Sites
variable {ps : List (Code × Mark)} {X Y V E W : Column} {k : ℕ} {a : Fin 80}

/-- The rows `64*P` up to `64*(P+q)` pay at site `a`, and their three words are stored. -/
def Paid (ps : List (Code × Mark)) (k : ℕ) (a : Fin 80) (V E W : Column) (P q : ℕ) : Prop :=
  ∀ i : Fin ps.length, 64*P ≤ i.val → i.val < 64*(P+q) →
    (V.raw i ≠ 0 ∧ E.raw i ≠ 0 ∧ W.raw i ≠ 0) ∧
    PayLaw k (shift (ps.get i).2.x (ps.get i).2.y a) (V.get i) (E.get i) (W.get i)

theorem paid_of {n P q : ℕ} (size : ps.length ≤ n) (c : Coords ps X Y)
    (h : payPages n P q k a X Y V E W = true) : Paid ps k a V E W P q := fun i lo up ↦ by
  have t := pages_get h (i.2.trans_le size) lo up
  simp only [payRow,Bool.and_eq_true] at t
  obtain ⟨⟨⟨⟨_,v⟩,e⟩,w⟩,t⟩ := t
  rw [(c i).1,(c i).2]
  exact ⟨⟨Nat.one_le_iff_ne_zero.mp (Nat.le_of_ble_eq_true v),Nat.one_le_iff_ne_zero.mp (Nat.le_of_ble_eq_true e),
    Nat.one_le_iff_ne_zero.mp (Nat.le_of_ble_eq_true w)⟩,payTest_iff.mp t⟩

theorem Paid.join {P q s : ℕ} (u : Paid ps k a V E W P q) (v : Paid ps k a V E W (P+q) s) :
    Paid ps k a V E W P (q+s) :=
  fun i lo up ↦ (Nat.lt_or_ge i.val (64*(P+q))).elim (u i lo) fun h ↦ v i h (by omega)

/-- The premise `pay` of `finite80_of_parts` at one site. -/
theorem Paid.all {q : ℕ} (u : Paid ps k a V E W 0 q) (size : ps.length ≤ 64*q) (i : Fin ps.length) :
    PayLaw k (shift (ps.get i).2.x (ps.get i).2.y a) (V.get i) (E.get i) (W.get i) :=
  (u i (by omega) (by have := i.2; omega)).2

/-- No read of the three columns fell on a missing record. -/
theorem Paid.present {q : ℕ} (u : Paid ps k a V E W 0 q) (size : ps.length ≤ 64*q) :
    V.Present ps.length ∧ E.Present ps.length ∧ W.Present ps.length :=
  have t (i : ℕ) (hi : i < ps.length) := (u ⟨i,hi⟩ (by simp) (by simp only; omega)).1
  ⟨fun i hi ↦ (t i hi).1,fun i hi ↦ (t i hi).2.1,fun i hi ↦ (t i hi).2.2⟩

end Sites

end Domino.Motif.Bind.SourceMarks
