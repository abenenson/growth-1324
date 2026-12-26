module

public import Growth1324.Lower.Finite.Copies.Stored.FirstPage

/-! # Refused rows: single records

The examples include changes to real data and a small invented frame.
Refusals are proved negations. The two named diagnostics stand around unnamed examples.

Tests over the whole page are in three modules of their own. They change every row, or every row that the defect
fits, in blocks of 128 rows. That the unchanged rows pass is `page_law`, and it is not tested again. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Ticks.Real
open Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Copy

local notation "tens" => (10^16 : ℕ)
local notation "low" => (11125177934813463 : ℕ)
local notation "high" => (11267831542479283 : ℕ)

/-- The test of a paid row at the real constants. -/
noncomputable abbrev paid (c : Cell) : Bool := cellOk tens low high frame c

noncomputable abbrev row (i : ℕ) : Cell := cellAt pageWord i

/-- Row `i` passes, and its change `f` does not. -/
noncomputable def splits (f : Cell → Cell) (i : ℕ) : Bool := paid (row i) && !paid (f (row i))

/-! ## Blocks of 128 rows -/

theorem row_paid {i : ℕ} (h : i < 512) : paid (row i) = true :=
  page_law.ok i (Nat.zero_le _) (h.trans_eq (Nat.zero_add 512).symm)

theorem splits_eq (f : Cell → Cell) {i : ℕ} (h : i < 512) : splits f i = !paid (f (row i)) := by
  rw [splits,row_paid h,Bool.true_and]

theorem range_blocks : List.range 512 =
    List.range' 0 128 ++ (List.range' 128 128 ++ (List.range' 256 128 ++ List.range' 384 128)) := by
  decide +kernel

theorem all_blocks {P : ℕ → Bool} (a : (List.range' 0 128).all P = true) (b : (List.range' 128 128).all P = true)
    (c : (List.range' 256 128).all P = true) (d : (List.range' 384 128).all P = true) :
    (List.range 512).all P = true := by
  rw [range_blocks,List.all_append,List.all_append,List.all_append,a,b,c,d]
  rfl

theorem count_blocks {P : ℕ → Bool} {a b c d : ℕ} (ha : (List.range' 0 128).countP P = a)
    (hb : (List.range' 128 128).countP P = b) (hc : (List.range' 256 128).countP P = c)
    (hd : (List.range' 384 128).countP P = d) : (List.range 512).countP P = a+(b+(c+d)) := by
  rw [range_blocks,List.countP_append,List.countP_append,List.countP_append,ha,hb,hc,hd]

theorem splits_all {f : Cell → Cell} (h : (List.range 512).all (fun i ↦ !paid (f (row i))) = true) :
    (List.range 512).all (splits f) = true := by
  rw [List.all_eq_true] at h ⊢
  intro i hi
  rw [splits_eq f (List.mem_range.mp hi)]
  exact h i hi

theorem splits_count (f : Cell → Cell) :
    (List.range 512).countP (splits f) = (List.range 512).countP fun i ↦ !paid (f (row i)) :=
  List.countP_congr fun i hi ↦ by rw [splits_eq f (List.mem_range.mp hi)]

/-! ## The two factors -/

/-- One unit more in either integer fails, and each fails its own test of `Floors.of_check`. -/
theorem floors_refused : Assembly.floorTest tens low high = true ∧
    Assembly.floorTest tens (low+1) high = false ∧ Assembly.floorTest tens low (high+1) = false ∧
    ¬Join.grid*(low+1)*tens ≤ unit*(low+1)*(low+1)+Join.grid*tens*tens ∧
    ¬(high+1)*(2*tens-low) ≤ tens*tens := by decide +kernel

/-- error: Tactic `decide` proved that the proposition
  Assembly.floorTest (10 ^ 16) (11125177934813463 + 1) 11267831542479283 = true
is false -/
#guard_msgs in
example : Assembly.floorTest tens (low+1) high = true := by decide +kernel

/-- error: Tactic `decide` proved that the proposition
  Assembly.floorTest (10 ^ 16) 11125177934813463 (11267831542479283 + 1) = true
is false -/
#guard_msgs in
example : Assembly.floorTest tens low (high+1) = true := by decide +kernel

/-! ## Cut lists -/

/-- Bank.one accepts the pairs ([2,1], [2,1]) and ([1,1], [1,2]). It refuses
the pair ([1,2], [1,2]). -/
theorem original_bank_refused : (Bank.one [2,1] [2,1]).ok = true ∧ (Bank.one [1,1] [1,2]).ok = true ∧
    (Bank.one [1,2] [1,2]).ok = false := by decide +kernel

/-- A small label with one deletion, over a source of one gap. Gap 1 passes. Gaps 0 and 2 do not, whichever of
the two factors is stored. -/
theorem ends_refused_small :
    let F (k : ℕ) : Frame := ⟨fun _ ↦ some ([1],tens),fun _ ↦ some ([k],[k]),[]⟩
    let c (t : ℕ) : Cell := ⟨32*32+2,0,0,t,t⟩
    cellOk tens low high (F 1) (c high) = true ∧
      ∀ t ∈ [low,high], cellOk tens low high (F 0) (c t) = false ∧ cellOk tens low high (F 2) (c t) = false := by
  decide +kernel

/-- An index past the menu, and one past the bank, read no record. -/
theorem absent_refused : frame.source 2400 = none ∧ (frame.cuts 281).isNone = true ∧
    splits (fun c ↦ { c with source := 2400 }) 511 = true ∧ splits (fun c ↦ { c with cut := 281 }) 511 = true ∧
    paid (row 512) = false := by decide +kernel

/-! ## Skipped rows, rows without a source, and the seed -/

/-- A skipped row passes every test but the ledger. So only the list of skipped labels keeps it out. -/
theorem skipped_refused : ∀ i ∈ [1,2], core tens low high frame (cellAt restWord i) = true ∧
    paid (cellAt restWord i) = false := by decide +kernel

/-- A label without a source is not paid. Given source 2399, it fails its own test. It also fails as a paid row,
both as it stands and with the empty cut list, factor one and the budget of that source. -/
theorem sourceless_refused : ∀ i ∈ [3,4,5], paid (cellAt restWord i) = false ∧
    noneOk { cellAt restWord i with source := 2399 } = false ∧
    paid { cellAt restWord i with source := 2399 } = false ∧
    paid { cellAt restWord i with source := 2399, cut := 0, tick := tens, budget := 1399181895949100288 } = false := by
  decide +kernel

/-- The budget of the seed before it was raised is refused, and so is a factor on the seed. -/
theorem old_seed_refused : seedOk tens frame (cellAt restWord 0) = true ∧
    seedOk tens frame { cellAt restWord 0 with budget := 2891032493643304 } = false ∧
    seedOk tens frame { cellAt restWord 0 with tick := low } = false ∧ paid (cellAt restWord 0) = false := by
  decide +kernel

/-! ## Labels -/

/-- The same row twice, and two rows in the wrong order. Each range passes alone, and the order of the keys fails. -/
theorem twice_refused :
    let one (i : ℕ) := pageOk tens low high frame pageWord (keyOf i+1) 1 i (keyOf i)
    one 0 = true ∧ one 1 = true ∧ keyOf 0+1 ≤ keyOf 1 ∧ ¬keyOf 0+1 ≤ keyOf 0 ∧ ¬keyOf 1+1 ≤ keyOf 0 := by
  decide +kernel

/-- No sheet has adjacent rows with one label, whatever else they store. -/
theorem no_sheet_twice {S lo hi : ℕ} {codes : List Code} (s : Copy.Sheet S lo hi codes) (a b : Line)
    (l r : List Line) (same : a.label = b.label) : s.rows ≠ l++a::b::r := by
  intro e
  have h := s.labels
  rw [e,List.map_append,List.map_cons,List.map_cons,same] at h
  have := (List.nodup_append.mp h).2.1
  simp at this

/-- A key that is not the key of its label: digits stop at 31, and a key needs its leading one. -/
theorem key_refused : paid { row 0 with key := 0 } = false ∧ paid { row 0 with key := (row 0).key+1 } = false ∧
    (Cell.mk 0 0 0 0 0).label = [] ∧ noneOk ⟨0,65535,65535,0,0⟩ = false := by decide +kernel

end Domino.Motif.Bind.Ticks.Real
