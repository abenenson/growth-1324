module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RegionOfRows
public import Growth1324.Lower.Finite.Prices.Chart.Rows.TreePlan

/-! # Refusals of the test of whole rows

Twenty edits of the stored numbers, of the addresses, of the plan and of the parameters are refused. The
unchanged data pass, by `rows_late` of `Growth1324.Lower.Finite.Prices.Chart.Rows.LastRows`. An edit is
refused by a component test. The lemmas `refuse_*` lift failures to `rowsOk` or `planOk`
as appropriate. The changed root fails the separate corner test.

The last section tests four guards. It gives examples where a weaker test passes
despite the change.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Checker.Direct.Chart.Whole.Rowwise

variable {g : Grid} {h : Params} {q : Plan} {size : ℕ → ℕ} {s : Store} {i a b : ℕ}

theorem rows_at (ok : rowsOk g h q size s a b = true) (ai : a ≤ i) (ib : i < b) :
    rowOk g h q size s i = true := by
  rw [rowsOk,Bool.and_eq_true,Grid.every_iff] at ok
  have x := ok.2 (i-a) (Nat.sub_lt_sub_right ai ib)
  rwa [atNat_eq,show Nat.add a (i-a) = i from Nat.add_sub_of_le ai] at x

theorem refuse_first (ai : a ≤ i) (ib : i < b) (bad : inRow g i (frontOk g h s i) = false) :
    rowsOk g h q size s a b = false := by
  refine Bool.eq_false_iff.mpr fun ok ↦ Bool.eq_false_iff.mp bad ?_
  have x := rows_at ok ai ib
  simp only [rowOk,atNat_eq,Bool.and_eq_true] at x
  rw [inRow_eq,frontOk,x.1.1.1.1.1,x.1.1.1.1.2,x.1.1.2,x.1.2]
  rfl

theorem refuse_word {k : ℕ} (hk : k < wordCount g.breadth) (ai : a ≤ i) (ib : i < b)
    (bad : inRow g i (fun m w ↦ wordAt g h q size s m w i k) = false) :
    rowsOk g h q size s a b = false := by
  refine Bool.eq_false_iff.mpr fun ok ↦ Bool.eq_false_iff.mp bad ?_
  have x := rows_at ok ai ib
  simp only [rowOk,atNat_eq,Bool.and_eq_true,Grid.every_iff] at x
  rw [inRow_eq,wordAt,Bool.and_eq_true]
  exact x.2 k hk

theorem refuse_size (bad : sizesOk g q size = false) : rowsOk g h q size s a b = false := by
  refine Bool.eq_false_iff.mpr fun ok ↦ Bool.eq_false_iff.mp bad ?_
  rw [rowsOk,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact ok.1.2

theorem refuse_plan {j : ℕ} (hj : j < g.breadth) (bad : columnOk g q j = false) : planOk g q = false := by
  refine Bool.eq_false_iff.mpr fun ok ↦ Bool.eq_false_iff.mp bad ?_
  have x := Grid.every_iff.mp ok j hj
  rwa [atNat_eq] at x

end Domino.Checker.Direct.Chart.Whole.Rowwise

namespace Domino.Motif.TreeChart.Refused
open Checker.Direct
open Checker.Direct.Chart
open Checker.Direct.Chart.Whole
open Checker.Direct.Chart.Whole.Rowwise
open MenuPage (config)

/-! ## Edits -/

/-- The store with word `k` of row `i` replaced by its image under `f`. -/
noncomputable def edited (i k : Nat) (f : Nat → Nat) (s : Store) : Store :=
  {s with word := fun a b ↦ bif Nat.beq a i && Nat.beq b k then f (s.word a b) else s.word a b}

/-- The store with `u` added to word `k` of row `i`. -/
noncomputable def raised (i k u : Nat) : Store := edited i k (Nat.add u) own

noncomputable def withRow (i : Nat) (f : Line → Line) (g : Grid) : Grid :=
  {g with row := fun a ↦ bif Nat.beq a i then f (g.row a) else g.row a}
noncomputable def withCol (j : Nat) (f : Line → Line) (g : Grid) : Grid :=
  {g with col := fun a ↦ bif Nat.beq a j then f (g.col a) else g.col a}
def newX (k u : Nat) (l : Line) : Line := {l with x := fun a ↦ bif Nat.beq a k then u else l.x a}
def newY (k u : Nat) (l : Line) : Line := {l with y := fun a ↦ bif Nat.beq a k then u else l.y a}

theorem words_at : wordCount table.breadth = 40 := by decide +kernel
theorem breadth_at : table.breadth = 2498 := rfl

/-- The word test of row 3313 on another store. -/
noncomputable def word (s : Store) (k : Nat) : Bool :=
  inRow table 3313 fun m w ↦ wordAt table config plan size s m w 3313 k

theorem word_refused {s : Store} {k : ℕ} (hk : k < 40) (bad : word s k = false) :
    rowsOk table config plan size s 3313 3321 = false :=
  refuse_word (i := 3313) (words_at ▸ hk) (by decide) (by decide) bad

/-! ## Stored numbers -/

/-- The unchanged words pass. -/
theorem same_words : [word own 0,word own 19] = [true,true] := by decide +kernel

/-- 1. The lower end of the second column, one unit more. -/
theorem low_end : rowsOk table config plan size (raised 3313 0 (2^192)) 3313 3321 = false :=
  word_refused (k := 0) (by decide) (by decide +kernel)

/-- 2. The lower end of the last cell of the range, one unit more. -/
theorem last_cell : rowsOk table config plan size (raised 3320 39 (2^192)) 3313 3321 = false :=
  refuse_word (i := 3320) (k := 39) (words_at ▸ by decide) (by decide) (by decide) (by decide +kernel)

/-- 3. One unit less and one unit more on the two sides of an edge of a word. -/
theorem word_edge : rowsOk table config plan size
    (edited 3313 3 (fun w ↦ Nat.sub w (2^(192*63))) (raised 3313 4 1)) 3313 3321 = false :=
  word_refused (k := 3) (by decide) (by decide +kernel)

/-- 4. A width, one unit more. -/
theorem width_end : rowsOk table config plan size (raised 3313 20 (2^(192*20+128))) 3313 3321 = false :=
  word_refused (k := 20) (by decide) (by decide +kernel)

/-- 5. One lane less one, carried into the next lane. -/
theorem lane_carry : rowsOk table config plan size (raised 3313 19 ((2^192-1)*2^(192*9))) 3313 3321 = false :=
  word_refused (k := 19) (by decide) (by decide +kernel)

/-- 6. An upper end above `2^128`: all bits of a lower end are set. -/
theorem high_end : rowsOk table config plan size
    (edited 3313 19 (fun w ↦ Nat.lor w ((2^128-1)*2^(192*3))) own) 3313 3321 = false :=
  refuse_first (i := 3313) (by decide) (by decide) (by decide +kernel)

/-- 7. One left column of a tail row. -/
theorem tail_row : rowsOk table config plan size (raised 3198 2 (2^(192*9+60))) 3313 3321 = false :=
  word_refused (k := 2) (by decide) (by decide +kernel)

/-- 8. One cell of a prefix row. -/
theorem prefix_row : rowsOk table config plan size (raised 3286 12 (2^(192*9+60))) 3313 3321 = false :=
  word_refused (k := 12) (by decide) (by decide +kernel)

/-- 9. Two words exchanged. -/
theorem words_exchanged : rowsOk table config plan size
    (edited 3313 19 (fun _ ↦ own.word 3313 20) (edited 3313 20 (fun _ ↦ own.word 3313 19) own)) 3313 3321 =
      false := word_refused (k := 19) (by decide) (by decide +kernel)

/-- 10. A word of a tail row missing. -/
theorem word_missing : rowsOk table config plan size (edited 899 7 (fun _ ↦ 0) own) 3313 3321 = false :=
  word_refused (k := 7) (by decide) (by decide +kernel)

/-- 11. The first cell of a row in its own table. -/
theorem own_table : rowsOk table config plan size
    {own with zero := fun i ↦ Nat.add (own.zero i) (bif Nat.beq i 3313 then 1 else 0)} 3313 3321 = false :=
  refuse_first (i := 3313) (by decide) (by decide) (by decide +kernel)

/-- 12. A cell past the last column. The region does not read it, so here the test asks for more than
the checker. -/
theorem past_breadth : rowsOk table config plan size (raised 3313 39 (5*2^(192*5))) 3313 3321 = false :=
  word_refused (k := 39) (by decide) (by decide +kernel)

/-! ## Addresses -/

/-- 13. A tail address of a row. -/
theorem row_tail : rowsOk (withRow 3313 (newY 1 3) table) config plan size own 3313 3321 = false :=
  refuse_first (i := 3313) (by decide) (by decide) (by decide +kernel)

/-- 14. A right address of a column. The unchanged column passes. -/
theorem col_right : columnOk table plan 1495 = true ∧
    planOk (withCol 1495 (newX 2 1001) table) plan = false :=
  ⟨by decide +kernel,refuse_plan (j := 1495) (by decide +kernel) (by decide +kernel)⟩

/-- 15. The left address of a turn. -/
theorem turn_left : planOk (withCol 1495 (newY 5 138) table) plan = false :=
  refuse_plan (j := 1495) (by decide +kernel) (by decide +kernel)

/-! ## Parameters -/

/-- 16. The root, one unit more at both ends. In a full row the root cancels from the remainder and only
changes its bound. Word 0 of row 3313 still passes. The corner test refuses the edit. -/
theorem root_more : shared.corner ⟨config.g,⟨config.root.lo+1,config.root.hi+1⟩⟩ = false := by decide +kernel
theorem root_unseen : inRow table 3313 (fun m w ↦
    wordAt table ⟨config.g,⟨config.root.lo+1,config.root.hi+1⟩⟩ plan size own m w 3313 0) = true := by
  decide +kernel

/-- 17. The growth, one unit more. -/
theorem growth_more : rowsOk table ⟨config.g+1,config.root⟩ plan size own 3313 3321 = false :=
  refuse_word (i := 3313) (k := 0) (words_at ▸ by decide) (by decide) (by decide) (by decide +kernel)

/-! ## The plan -/

noncomputable def withTurns (j : Nat) (f : List Nat → List Nat) : Plan :=
  {plan with turns := fun a ↦ bif Nat.beq a j then f (plan.turns a) else plan.turns a}

/-- 18. A turn left out. -/
theorem turn_out : planOk table (withTurns 1495 List.tail) = false :=
  refuse_plan (j := 1495) (by decide +kernel) (by decide +kernel)

/-- 19. A turn used twice. -/
theorem turn_twice : planOk table (withTurns 1495 (5 :: ·)) = false :=
  refuse_plan (j := 1495) (by decide +kernel) (by decide +kernel)

/-- 20. The tail of another column. -/
theorem tail_other : planOk table {plan with tail := fun a ↦ bif Nat.beq a 1495 then 1325 else plan.tail a} =
    false := refuse_plan (j := 1495) (by decide +kernel) (by decide +kernel)

/-- Also a wrong hint for the length of a column. -/
theorem size_other : rowsOk table config plan (fun j ↦ bif Nat.beq j 5 then 1 else size j) own 3313 3321 =
    false := refuse_size (by decide +kernel)

/-! ## Four more guards -/

/-- Guard 1. Row 3313 is a full row. Its last tail is row 3312 here, and row 3312 has the tails that the
chain asks for. The chain accepts this, and the test of the full row refuses it. -/
noncomputable def otherLast : Grid := withRow 3313 (newY 14 3312) (withRow 3312 (newY 13 3282) table)
theorem guard_full : [inRow table 3313 (fun m w ↦ cutsOk table m w 3313),
    every 14 (fun k ↦ atNat ((otherLast.row 3313).y (Nat.succ k)) fun u ↦
      Nat.beq ((otherLast.row u).y k) ((otherLast.row 3313).y k)),
    inRow otherLast 3313 (fun m w ↦ cutsOk otherLast m w 3313)] = [true,true,false] := by decide +kernel
theorem guard_full_rows : rowsOk otherLast config plan size own 3313 3321 = false :=
  refuse_first (i := 3313) (by decide) (by decide) (by decide +kernel)

/-- Guard 2. One bit above the last lane of a word. All 64 upper endpoints read as before. -/
theorem guard_word : [wordOk own 3313 39,
    every 64 (fun v ↦ Nat.beq ((raised 3313 39 (2^12288)).total 3313 (2496+v)).hi (own.total 3313 (2496+v)).hi),
    wordOk (raised 3313 39 (2^12288)) 3313 39] = [true,true,false] := by decide +kernel
theorem guard_word_rows : rowsOk table config plan size (raised 3313 39 (2^12288)) 3313 3321 = false :=
  refuse_first (i := 3313) (by decide) (by decide) (by decide +kernel)

/-- Guard 3. The stored corner is not the root, or the axis does not start at row zero. The corner test
does not see the second edit, so `RegionOfRows` asks for it. -/
theorem guard_corner : [shared.corner config,shared.corner ⟨config.g,⟨config.root.lo,config.root.hi+1⟩⟩,
    (own.on {table with axis := fun j ↦ bif Nat.beq j 0 then 1 else table.axis j}).corner config] =
      [true,false,true] := by decide +kernel
theorem guard_axis : ¬ ({table with axis := fun j ↦ bif Nat.beq j 0 then 1 else table.axis j} : Grid).axis 0 = 0 :=
  by decide +kernel
theorem guard_axis_zero : zeroOk {table with axis := fun j ↦ bif Nat.beq j 0 then 1 else table.axis j} own =
    false := by
  refine Bool.eq_false_iff.mpr fun ok ↦ ?_
  have x := Grid.every_iff.mp (zeroOk_eq ▸ ok) 0 (by decide +kernel)
  have y : zeroAt {table with axis := fun j ↦ bif Nat.beq j 0 then 1 else table.axis j} own 0 = false := by
    decide +kernel
  exact Bool.eq_false_iff.mp y x

/-- Guard 4. An address outside the chart, and a column with 19 letters. -/
theorem guard_address : planOk (withCol 1495 (newY 2 2498) table) plan = false :=
  refuse_plan (j := 1495) (by decide +kernel) (by decide +kernel)
theorem guard_length : planOk (withCol 1495 (fun l ↦ {l with key := List.replicate 19 0}) table) plan = false :=
  refuse_plan (j := 1495) (by decide +kernel) (by decide +kernel)
theorem guard_row_length : inRow (withRow 3313 (fun l ↦ {l with key := List.replicate 19 0}) table) 3313
    (fun m w ↦ cutsOk (withRow 3313 (fun l ↦ {l with key := List.replicate 19 0}) table) m w 3313) = false := by
  decide +kernel

end Domino.Motif.TreeChart.Refused
