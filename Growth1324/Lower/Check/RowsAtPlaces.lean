module

public import Growth1324.Lower.Finite.Rates.AllRates
public import Growth1324.Lower.Finite.Copies.Stored.AllCopies
public import Growth1324.Lower.Data.Bills.Pages.Table

/-! # The rows of the real sheet at the places of the real menu

Three finite facts join the sheet of all copies to its neighbors.

* The codes of the 2,400 sources are complete profiles (`whole`).
* Each of the 59,649 rows has its label in the menu (`listed`). Rows and places are both in the order of their keys,
  so one walk over the places finds all rows, one after the other.
* The bill store has the same rows (`same_cell`). Both tables use 117 words of up to 512 rows, so the words are
  compared and not the rows. -/
@[expose] public section
set_option autoImplicit false

namespace Domino.Motif.Bind.Ticks

/-! ## A rope against a store of words -/

/-- Compare pages with `f k, f (k+1), …` for `n` requested rows, allowing at most `size` rows per page. -/
def Rope.words (f : ℕ → ℕ) (size : ℕ) : Rope → ℕ → ℕ → Bool
  | .page w, k, n => Nat.ble n size && Nat.beq w (f k)
  | .fork m a b, k, n => Nat.beq (m%size) 0 && (Nat.ble m n && (a.words f size k m && b.words f size (k+m/size) (n-m)))

theorem Rope.words_cell {f : ℕ → ℕ} {size : ℕ} (pos : 0 < size) {t : Rope} {k n : ℕ}
    (h : t.words f size k n = true) {i : ℕ} (hi : i < n) : t.cell i = cellAt (f (k+i/size)) (i%size) := by
  induction t generalizing k n i with
  | page w =>
    rw [words,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at h
    rw [Rope.cell,Nat.div_eq_of_lt (hi.trans_le h.1),Nat.mod_eq_of_lt (hi.trans_le h.1),h.2,Nat.add_zero]
  | fork m a b ha hb =>
    simp only [words,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at h
    obtain ⟨z,_,x,y⟩ := h
    rcases Nat.lt_or_ge i m with lt|ge
    · rw [Rope.cell_left m a b lt]
      exact ha x lt
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ge
    obtain ⟨q,rfl⟩ := Nat.dvd_of_mod_eq_zero z
    rw [Rope.cell_right,hb y (by omega),Nat.mul_div_cancel_left _ pos,Nat.mul_add_div pos,Nat.mul_add_mod,Nat.add_assoc]

end Domino.Motif.Bind.Ticks

namespace Domino.Motif.Bind.Rule.Real
open Forest Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Copy
open Checker.Direct.Chart (wholeOk)
open Ticks (cellOk_core core_key)
open Ticks.Real (ps law frame)
open Ticks.Full (table table_law sheet picks found)

private theorem force_eq {α : Type} (n : ℕ) (f : ℕ → α) : Matched.force n f = f n := Shard.force_eq n f

/-! ## The bill store has the same rows -/

theorem same_words : table.words BillTest.Store.rowWord 512 0 59649 = true := by decide +kernel

/-- **Row `i` of the sheet is row `i` of the bill store.** -/
theorem same_cell : ∀ i < 59649, table.cell i = BillTest.Store.cell i := fun i hi ↦ by
  rw [Ticks.Rope.words_cell (by decide) same_words hi,Nat.zero_add]
  rfl

/-! ## The sources -/

/-- **The premise `whole`.** -/
theorem whole : wholeOk ps = true := by decide +kernel

/-! ## Rows at places -/

/-- Go through the places `i, …, i+n-1` with the next row `j`. A place whose key is the key of that row takes it.
The result is the next row after that. -/
def takeRows (name row : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, j => j
  | n+1, i, j => Matched.force (i+1) fun k ↦ bif Nat.beq (name i) (row j) then
      Matched.force (j+1) fun l ↦ takeRows name row n k l else takeRows name row n k j

/-- Every row that was passed stands at a place that was passed. -/
theorem takeRows_sound {name row : ℕ → ℕ} {n i j : ℕ} {t : ℕ} (lo : j ≤ t) (hi : t < takeRows name row n i j) :
    ∃ p, i ≤ p ∧ p < i+n ∧ name p = row t := by
  induction n generalizing i j with
  | zero => exact absurd (lo.trans_lt hi) (lt_irrefl _)
  | succ n ih =>
    rw [takeRows,force_eq] at hi
    cases c : Nat.beq (name i) (row j) with
    | false =>
      rw [c,Bool.cond_false] at hi
      obtain ⟨p,l,r,e⟩ := ih lo hi
      exact ⟨p,by omega,by omega,e⟩
    | true =>
      rw [c,Bool.cond_true,force_eq] at hi
      rcases lo.eq_or_lt with rfl|lt
      · exact ⟨i,le_rfl,by omega,Nat.beq_eq.mp c⟩
      obtain ⟨p,l,r,e⟩ := ih lt hi
      exact ⟨p,by omega,by omega,e⟩

/-- The key of a place as the stored rates have it. -/
noncomputable def nameAt (i : ℕ) : ℕ := Stored.nameKey (Stored.allData i)

/-- The key of a row. -/
noncomputable def rowKey (j : ℕ) : ℕ := (table.cell j).key

theorem take0 : takeRows nameAt rowKey 4096 0 0 = 4095 := by decide +kernel
theorem take1 : takeRows nameAt rowKey 4096 4096 4095 = 8191 := by decide +kernel
theorem take2 : takeRows nameAt rowKey 4096 8192 8191 = 12287 := by decide +kernel
theorem take3 : takeRows nameAt rowKey 4096 12288 12287 = 16383 := by decide +kernel
theorem take4 : takeRows nameAt rowKey 4096 16384 16383 = 20479 := by decide +kernel
theorem take5 : takeRows nameAt rowKey 4096 20480 20479 = 24575 := by decide +kernel
theorem take6 : takeRows nameAt rowKey 4096 24576 24575 = 28671 := by decide +kernel
theorem take7 : takeRows nameAt rowKey 4096 28672 28671 = 32767 := by decide +kernel
theorem take8 : takeRows nameAt rowKey 4096 32768 32767 = 36863 := by decide +kernel
theorem take9 : takeRows nameAt rowKey 4096 36864 36863 = 40959 := by decide +kernel
theorem take10 : takeRows nameAt rowKey 4096 40960 40959 = 45054 := by decide +kernel
theorem take11 : takeRows nameAt rowKey 4096 45056 45054 = 49149 := by decide +kernel
theorem take12 : takeRows nameAt rowKey 4096 49152 49149 = 53245 := by decide +kernel
theorem take13 : takeRows nameAt rowKey 4096 53248 53245 = 57341 := by decide +kernel
theorem take14 : takeRows nameAt rowKey 2656 57344 57341 = 59649 := by decide +kernel

/-- **Every row stands at a place of the menu.** -/
theorem row_place {j : ℕ} (hj : j < 59649) : ∃ i < 60000, key i = (table.cell j).key := by
  have part {n i a b : ℕ} (h : takeRows nameAt rowKey n i a = b) (top : i+n ≤ 60000) (lo : a ≤ j) (hi : j < b) :
      ∃ i < 60000, key i = (table.cell j).key := by
    subst h
    obtain ⟨p,_,r,e⟩ := takeRows_sound lo hi
    exact ⟨p,by omega,(rate_present (show p < 60000 by omega)).2.symm.trans e⟩
  rcases Nat.lt_or_ge j 4095 with h|h0
  · exact part take0 (by decide) (Nat.zero_le _) h
  rcases Nat.lt_or_ge j 8191 with h|h1
  · exact part take1 (by decide) h0 h
  rcases Nat.lt_or_ge j 12287 with h|h2
  · exact part take2 (by decide) h1 h
  rcases Nat.lt_or_ge j 16383 with h|h3
  · exact part take3 (by decide) h2 h
  rcases Nat.lt_or_ge j 20479 with h|h4
  · exact part take4 (by decide) h3 h
  rcases Nat.lt_or_ge j 24575 with h|h5
  · exact part take5 (by decide) h4 h
  rcases Nat.lt_or_ge j 28671 with h|h6
  · exact part take6 (by decide) h5 h
  rcases Nat.lt_or_ge j 32767 with h|h7
  · exact part take7 (by decide) h6 h
  rcases Nat.lt_or_ge j 36863 with h|h8
  · exact part take8 (by decide) h7 h
  rcases Nat.lt_or_ge j 40959 with h|h9
  · exact part take9 (by decide) h8 h
  rcases Nat.lt_or_ge j 45054 with h|h10
  · exact part take10 (by decide) h9 h
  rcases Nat.lt_or_ge j 49149 with h|h11
  · exact part take11 (by decide) h10 h
  rcases Nat.lt_or_ge j 53245 with h|h12
  · exact part take12 (by decide) h11 h
  rcases Nat.lt_or_ge j 57341 with h|h13
  · exact part take13 (by decide) h12 h
  exact part take14 (by decide) h13 hj

/-- The label of a row has the key of that row. -/
theorem row_key {j : ℕ} (hj : j < 59649) : codeKey (table.cell j).label = some (table.cell j).key :=
  core_key (cellOk_core (table_law.ok j (Nat.zero_le j) (by omega)))

/-- A place with the key of a row has its label. -/
theorem row_label {i j : ℕ} (hi : i < 60000) (hj : j < 59649) (e : key i = (table.cell j).key) :
    widths (label i) = (table.cell j).label := by
  have k : codeKey (widths (label i)) = some (key i) := labelAt_key names_up hi
  rw [e] at k
  exact codeKey_inj k (row_key hj)

/-- **The premise `listed`.** Each label of the sheet is a label of the menu. -/
theorem listed : ∀ e ∈ sheet.rows, ∃ i < 60000, digits (label i) = e.label := by
  intro e he
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem he
  have lt : j < 59649 := hj.trans_eq Ticks.Full.rows_length
  obtain ⟨i,hi,same⟩ := row_place lt
  have r := congrArg Line.label (Ticks.Full.row ⟨j,hj⟩)
  rw [Nat.zero_add] at r
  exact ⟨i,hi,(row_label hi lt same).trans r.symm⟩

/-! ## Which places are paid -/

/-- A code is paid exactly if it is the label of a row. -/
theorem paid_iff (p : Code) : picks.paid p = true ↔ ∃ j < 59649, (table.cell j).label = p := by
  rw [Assembly.paid_eq sheet found p,← Assembly.picksOf_eq,Option.isSome_iff_exists]
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨j,_,e⟩ := sheet.pick_label ht
    have r := congrArg Line.label (Ticks.Full.row j)
    rw [Nat.zero_add] at r
    exact ⟨j.val,j.2.trans_eq Ticks.Full.rows_length,r.symm.trans e⟩
  · rintro ⟨j,hj,e⟩
    have r := congrArg Line.label (Ticks.Full.row ⟨j,hj.trans_eq Ticks.Full.rows_length.symm⟩)
    rw [Nat.zero_add] at r
    exact ⟨_,(congrArg sheet.pick (r.trans e)).symm.trans (sheet.pick_row _)⟩

/-- **A place with the key of a row is paid**, and it has the label of that row. -/
theorem paid_row {i j : ℕ} (hi : i < 60000) (hj : j < 59649) (e : key i = (table.cell j).key) :
    widths (label i) = (table.cell j).label ∧ picks.paid (widths (label i)) = true :=
  have l := row_label hi hj e
  ⟨l,(paid_iff _).mpr ⟨j,hj,l.symm⟩⟩

/-- **Any other place is not paid.** -/
theorem unpaid {i : ℕ} (hi : i < 60000) (no : ∀ j < 59649, (table.cell j).key ≠ key i) :
    picks.paid (widths (label i)) = false := by
  rw [← Bool.not_eq_true]
  intro p
  obtain ⟨j,hj,e⟩ := (paid_iff _).mp p
  have k : codeKey (widths (label i)) = some (key i) := labelAt_key names_up hi
  rw [← e,row_key hj,Option.some.injEq] at k
  exact no j hj k

end Domino.Motif.Bind.Rule.Real
