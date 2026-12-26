module

public import Growth1324.Lower.Finite.Walks.ReadsByPlace
public import Growth1324.Lower.Check.AssembledRecord

/-! # The record of one site, with its stored words present

A site stores two columns of slacks at depth zero and one column of kept rows, 64 bits for each number. A word
that is not stored reads as zero. Nonnegativity alone cannot distinguish this from a stored zero. So the record
asks for more than the laws do: `Book.ok` accepts a column of `n` words only if

* it has exactly the pages that `n` words need,
* no bit stands past the last word,
* every word is positive and below 2^63.

Then a read is not zero exactly at the places below `n` (`Book.stored_iff`). `SiteRecord` holds this test for
all three columns. With a valid nonempty index and successful place lookups, `SiteRecord.present` proves that
each indexed label reads stored words for the two slacks, the empty row and any required kept row.

**Not covered.** These tests do not say that a row belongs to its label, and they compare no number of a column
with its source. They do not test `a`, `b` and `z` either, which may be zero. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.Bind.Rule
open Checker Checker.Direct

/-! ## Stored columns -/

/-- Chapters of 32 pages, 64 words for each page. -/
abbrev Book := List (List ℕ)

namespace Book

/-- `List.getD` by a direct recursor, with the same default on a missing entry. -/
def pick {α : Type} (d : α) (l : List α) : ℕ → α :=
  List.rec (motive := fun _ ↦ ℕ → α) (fun _ ↦ d) (fun x _ ih n ↦ Nat.casesOn (motive := fun _ ↦ α) n x ih) l

theorem pick_eq {α : Type} (d : α) (l : List α) (n : ℕ) : pick d l n = l.getD n d := by
  induction l generalizing n with
  | nil => rfl
  | cons x l ih => cases n with
    | zero => rfl
    | succ n => exact ih n

def page (b : Book) (p : ℕ) : ℕ := pick 0 (pick [] b (Nat.div p 32)) (Nat.mod p 32)

theorem page_eq (b : Book) (p : ℕ) : b.page p = (List.getD b (p/32) []).getD (p%32) 0 := by
  rw [page,pick_eq,pick_eq]
  rfl

/-- Word `i`, or zero where nothing is stored. -/
def word (b : Book) (i : ℕ) : ℕ := Matched.field (b.page (Nat.div i 64)) 64 (Nat.mod i 64)

theorem word_eq (b : Book) (i : ℕ) : b.word i = Matched.field ((List.getD b (i/64/32) []).getD (i/64%32) 0) 64 (i%64) := by
  rw [word,page_eq]
  rfl

def value (b : Book) (i : ℕ) : ℤ := (b.word i : ℕ)

/-- The first `w` words are positive and below 2^63, and no bit stands past them. -/
def pageOk (x w : ℕ) : Bool := Nat.beq (Nat.shiftRight x (64*w)) 0 &&
  (List.range w).all fun j ↦ Matched.force (Matched.field x 64 j) fun v ↦
    Nat.ble 1 v && Nat.blt v 9223372036854775808

/-- The pages hold exactly `n` words. A page without a word is refused, and so is a missing page. -/
def pagesOk : List ℕ → ℕ → Bool
  | [], n => Nat.beq n 0
  | x::l, n => Nat.blt 0 n && pageOk x (min n 64) && pagesOk l (n-64)

/-- The column holds exactly `n` words, and all of them are positive. -/
def ok : Book → ℕ → Bool
  | [], n => Nat.beq n 0
  | c::l, n => Nat.blt 0 n && pagesOk c (min n 2048) && ok l (n-2048)

private theorem page_word {x w : ℕ} (h : pageOk x w = true) (j : ℕ) :
    (j < w → 0 < Matched.field x 64 j ∧ Matched.field x 64 j < 2^63) ∧
      (w ≤ j → Matched.field x 64 j = 0) := by
  rw [pageOk,Bool.and_eq_true,Nat.beq_eq,List.all_eq_true] at h
  refine ⟨fun hj ↦ ?_,fun hj ↦ ?_⟩
  · have g := h.2 j (List.mem_range.mpr hj)
    rw [show Matched.force (Matched.field x 64 j) _ = _ from Shard.force_eq _ _,Bool.and_eq_true,Nat.ble_eq,
      Nat.blt_eq] at g
    exact g
  have a : x/2^(64*w) = 0 := by rw [← Nat.shiftRight_eq_div_pow]; exact h.1
  have b : x < 2^(64*w) := (Nat.div_eq_zero_iff.mp a).resolve_left (Nat.two_pow_pos _).ne'
  have c : x < 2^(64*j) := b.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  have d : Nat.shiftRight x (64*j) = 0 := by
    change x >>> (64*j) = 0
    rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt c]
  rw [Matched.field,d]
  exact Nat.zero_and _

private theorem pages_word {l : List ℕ} {n : ℕ} (h : pagesOk l n = true) (i : ℕ) :
    (i < n → 0 < Matched.field (l.getD (i/64) 0) 64 (i%64) ∧
      Matched.field (l.getD (i/64) 0) 64 (i%64) < 2^63) ∧
      (n ≤ i → Matched.field (l.getD (i/64) 0) 64 (i%64) = 0) := by
  induction l generalizing n i with
  | nil =>
    rw [pagesOk,Nat.beq_eq] at h
    subst h
    refine ⟨fun a ↦ absurd a (Nat.not_lt_zero _),fun _ ↦ ?_⟩
    rw [List.getD_nil,Matched.field,show Nat.shiftRight 0 _ = 0 from Nat.zero_shiftRight _]
    exact Nat.zero_and _
  | cons x l ih =>
    rw [pagesOk,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at h
    obtain ⟨⟨pos,one⟩,rest⟩ := h
    by_cases c : i < 64
    · rw [Nat.div_eq_of_lt c,Nat.mod_eq_of_lt c,List.getD_cons_zero]
      have g := page_word one i
      exact ⟨fun a ↦ g.1 (by omega),fun a ↦ g.2 (by omega)⟩
    have g := ih rest (i-64)
    rw [show (i-64)/64 = i/64-1 by omega,show (i-64)%64 = i%64 by omega] at g
    rw [show i/64 = i/64-1+1 by omega,List.getD_cons_succ]
    exact ⟨fun a ↦ g.1 (by omega),fun a ↦ g.2 (by omega)⟩

private theorem word_read {b : Book} {n : ℕ} (h : b.ok n = true) (i : ℕ) :
    (i < n → 0 < b.word i ∧ b.word i < 2^63) ∧ (n ≤ i → b.word i = 0) := by
  induction b generalizing n i with
  | nil =>
    rw [ok,Nat.beq_eq] at h
    subst h
    refine ⟨fun a ↦ absurd a (Nat.not_lt_zero _),fun _ ↦ ?_⟩
    rw [word_eq,List.getD_nil,List.getD_nil,Matched.field,
      show Nat.shiftRight 0 _ = 0 from Nat.zero_shiftRight _]
    exact Nat.zero_and _
  | cons c l ih =>
    rw [ok,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at h
    obtain ⟨⟨pos,one⟩,rest⟩ := h
    by_cases d : i < 2048
    · have g := pages_word one i
      rw [word_eq,show i/64/32 = 0 by omega,List.getD_cons_zero,show i/64%32 = i/64 by omega]
      exact ⟨fun a ↦ g.1 (by omega),fun a ↦ g.2 (by omega)⟩
    have g := ih rest (i-2048)
    have e : word (c::l) i = word l (i-2048) := by
      rw [word_eq,word_eq,show (i-2048)/64/32 = i/64/32-1 by omega,show (i-2048)/64%32 = i/64%32 by omega,
        show (i-2048)%64 = i%64 by omega,show i/64/32 = i/64/32-1+1 by omega,List.getD_cons_succ]
      rfl
    rw [e]
    exact ⟨fun a ↦ g.1 (by omega),fun a ↦ g.2 (by omega)⟩

/-- **A read is stored exactly below `n`.** -/
theorem stored_iff {b : Book} {n : ℕ} (h : b.ok n = true) (i : ℕ) : b.word i ≠ 0 ↔ i < n :=
  ⟨fun ne ↦ not_le.mp fun le ↦ ne ((word_read h i).2 le),fun lt ↦ ((word_read h i).1 lt).1.ne'⟩

/-- A stored word is positive, and signed and unsigned readers agree on it. -/
theorem word_range {b : Book} {n : ℕ} (h : b.ok n = true) {i : ℕ} (hi : i < n) :
    0 < b.word i ∧ b.word i < 2^63 := (word_read h i).1 hi

theorem value_pos {b : Book} {n : ℕ} (h : b.ok n = true) {i : ℕ} (hi : i < n) : 0 < b.value i :=
  Int.natCast_pos.mpr (word_range h hi).1

/-- The number of pages is the least that holds `n` words. -/
theorem pages_length {l : List ℕ} {n : ℕ} (h : pagesOk l n = true) : l.length = (n+63)/64 := by
  induction l generalizing n with
  | nil => rw [pagesOk,Nat.beq_eq] at h; subst h; rfl
  | cons x l ih =>
    rw [pagesOk,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at h
    rw [List.length_cons,ih h.2]
    omega

/-- If two accepted columns of length `n` agree below `n`, their word functions agree everywhere. -/
theorem same_words {b c : Book} {n : ℕ} (hb : b.ok n = true) (hc : c.ok n = true)
    (h : ∀ i < n, b.word i = c.word i) : b.word = c.word := funext fun i ↦
  (Nat.lt_or_ge i n).elim (h i) fun le ↦ by rw [(word_read hb i).2 le,(word_read hc i).2 le]

end Book

/-! ## The record -/

/-- What is stored for one site. `rows` is the number of kept rows of the shared index `t`, and `n` that of the
sources. The last three fields are the tests of presence. -/
structure SiteRecord (t : KeptIndex) (rows n : ℕ) where
  chain : ChainTable
  /-- Slacks at depth zero in the exact mode, in the order of the labels. -/
  exact : Book
  /-- The same in the masked mode. -/
  masked : Book
  /-- Five words for each kept row. The first row is that of the empty label. -/
  kept : Book
  power : ℕ
  point : Fin n → ℤ
  expo : Fin n → ℤ
  discount : Fin n → ℤ
  bills : BillTable
  exact_ok : exact.ok t.size = true
  masked_ok : masked.ok t.size = true
  kept_ok : kept.ok (5*rows) = true

namespace SiteRecord
variable {t : KeptIndex} {rows n : ℕ} (D : SiteRecord t rows n)

/-- The column of a mode. -/
def zero (b : Bool) (i : ℕ) : ℤ := bif b then D.masked.value i else D.exact.value i

/-- The slack of a label at depth zero, by its place. -/
def slack (place : Forest → Option ℕ) (b : Bool) (f : Forest) : ℤ := match place f with
  | some i => D.zero b i
  | none => 0

/-- The site data that the record gives. The empty row and the kept rows come from the one column. -/
def data (place : Forest → Option ℕ) : Assembly.SiteData n where
  chain := D.chain
  slack := D.slack place
  empty := D.kept.value
  kept := t.rowAt place D.kept.value
  power := D.power
  point := D.point
  expo := D.expo
  discount := D.discount
  bills := D.bills

theorem data_floors (place : Forest → Option ℕ) (R : RateTable) :
    (D.data place).floors R = t.floors D.chain R (D.slack place) place D.kept.value := rfl

variable {place : Forest → Option ℕ} {label : ℕ → Forest}

theorem slack_label {i : ℕ} (found : place (label i) = some i) (b : Bool) :
    D.slack place b (label i) = D.zero b i := by rw [slack,found]

/-- **Every read is a read of a stored word** at `label i` for `i < t.size`, given the index law and successful lookup.

* the slack of each mode is the word at the place of the label, and that word is stored;
* the kept row is given exactly for the labels that need one, and its five words are stored;
* the five words of the empty row are stored. -/
theorem present (law : t.Law rows) (some_label : 0 < t.size) (found : ∀ i < t.size, place (label i) = some i)
    {i : ℕ} (hi : i < t.size) :
    (∀ b, (D.data place).slack b (label i) = ((bif b then D.masked.word i else D.exact.word i : ℕ) : ℤ) ∧
      0 < (D.data place).slack b (label i)) ∧
    ((¬t.Target i ∧ (D.data place).kept (label i) = none) ∨
      (t.Target i ∧ ∃ k < rows, t.targets[k]? = some i ∧
        (D.data place).kept (label i) = some (fun d ↦ D.kept.value (5*k+d)) ∧
        ∀ d < 5, 0 < D.kept.value (5*k+d))) ∧
    ∀ d < 5, (D.data place).empty d = D.kept.value d ∧ 0 < (D.data place).empty d := by
  refine ⟨fun b ↦ ?_,?_,fun d hd ↦ ⟨rfl,?_⟩⟩
  · change D.slack place b (label i) = _ ∧ 0 < D.slack place b (label i)
    rw [D.slack_label (found i hi)]
    cases b
    · exact ⟨rfl,Book.value_pos D.exact_ok hi⟩
    exact ⟨rfl,Book.value_pos D.masked_ok hi⟩
  · by_cases target : t.Target i
    · refine .inr ⟨target,?_⟩
      have ne := (law.exact i hi).mpr target
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero ne
      have pos := law.position hi ne
      rw [hk,Nat.succ_sub_one] at pos
      have lt : k < rows := by
        rw [← law.length]
        exact (List.getElem?_eq_some_iff.mp pos).1
      refine ⟨k,lt,pos,?_,fun d hd ↦ Book.value_pos D.kept_ok (by omega)⟩
      change t.rowAt place D.kept.value (label i) = _
      simp only [KeptIndex.rowAt,found i hi,hk]
    exact .inl ⟨target,law.silent hi (found i hi) target⟩
  refine Book.value_pos D.kept_ok ?_
  have : 0 < rows := by
    rw [← law.length]
    exact List.length_pos_of_mem (law.mem.mpr ⟨some_label,.inl rfl⟩)
  omega

/-- The tables of the site by places. `rate`, `upper`, `keep` and `drop` do not depend on the site. -/
def table (rate : Bool → ℕ → ℕ → ℤ) (upper : ℕ → ℕ → ℤ) (keep due : ℕ → ℤ) (m : ℕ) : PlaceTable where
  rate := rate
  upper := upper
  slack := slackAt D.chain rate D.zero D.kept.value
  lower := lowerAt D.chain rate D.zero t D.kept.value
  charge := chargesAt D.chain keep due t.drop m

/-- They are the tables that the premises of the finite record read through the labels. -/
theorem table_agrees {m : ℕ} (N : Suffixes label t.drop t.size m)
    (found : ∀ i < t.size, place (label i) = some i) {R : RateTable} {rate : Bool → ℕ → ℕ → ℤ}
    {upper : ℕ → ℕ → ℤ} (rates : ∀ b, ∀ i < t.size, ∀ d ≤ 4, rate b i d = R.rate b (label i) d)
    (uppers : ∀ i < t.size, ∀ d ≤ 4, upper i d = R.upper (label i) d) {codes : Forest → Code}
    {picks : PickTable ℕ} {T : RunTable} {keep due : ℕ → ℤ}
    (dues : Dues label t.size codes picks.paid T D.bills keep due) :
    (D.table rate upper keep due m).Agrees label t.size R ((D.data place).floors R)
      ((D.data place).charges codes picks T) where
  rate := rates
  upper := uppers
  slack b _ hi _ hd := slackAt_eq N rates (fun b i hi _ ↦ (D.slack_label (found i hi) b).symm) _ b hi hd
  lower _ hi _ hd := lowerAt_eq N rates (fun b i hi _ ↦ (D.slack_label (found i hi) b).symm) found hi hd
  charge _ hi := chargesAt_eq N dues hi

end SiteRecord

end Domino.Motif.Bind.Rule
