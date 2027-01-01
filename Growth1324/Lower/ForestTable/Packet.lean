module

public import Growth1324.Lower.ForestTable.Closed
public import Growth1324.Lower.ForestTable.Grid
public import Growth1324.Lower.ForestTable.Checks.Catalog
public import Growth1324.Lower.ForestTable.Checks.Marks
public import Growth1324.Lower.ForestTable.Checks.Matches
public import Growth1324.Lower.ForestTable.Checks.Prices
public import Growth1324.Lower.ForestTable.Checks.Claims0
public import Growth1324.Lower.ForestTable.Checks.Claims1
public import Growth1324.Lower.ForestTable.Checks.Claims2
public import Growth1324.Lower.ForestTable.Checks.Claims3
public import Growth1324.Lower.ForestTable.Checks.Claims4
public import Growth1324.Lower.ForestTable.Checks.Rows0
public import Growth1324.Lower.ForestTable.Checks.Rows1
public import Growth1324.Lower.ForestTable.Checks.Rows2
public import Growth1324.Lower.ProductRows.Acceptance
public import Growth1324.Lower.TreeCoefficients.SparsePacket

@[expose] public section

/-!
# The table as a packet

`table` is the packet of the numbers in `Data`, with 411 shapes. The tests of `Checks` give its conditions: the shapes
are different, the constants are at most the entries of the grid, the claims are closed, and the rows are accepted.
-/

namespace Growth1324.Lower.ForestTable
open TreeGaps ProductRows ProductRows.Table BlockRenewal TreeCoefficients
open MaskedJoins (node children Inside discount discount_bounds)
noncomputable section

/-- The rows, with 411 coordinates. -/
def sheet : Sheet 411 := certificate.sheet

/-- The numbers of the table: shapes, claims, rows with loads, and the grid. -/
def table : SparsePacket floorSeven ∅ 411 where
  cutoff := 8
  grid := costs.grid store
  coord := store.coord
  sheet := sheet
  lines := certificate.lines
  incoming := certificate.incoming
  claims := store.claims

/-! ## The tests of the claims -/

theorem catalog : store.Catalog where
  split := Checks.split
  cons d := Checks.cons d d.zero_le
  shape i := Checks.shape i i.zero_le
  past := Checks.past

theorem rows_join (a m n b : ℕ) (h : a + m = b) : rowsFrom a m ++ rowsFrom b n = rowsFrom a (m + n) := by
  rw [rowsFrom, rowsFrom, ← h, ← List.map_append, List.range'_append_1, rowsFrom]

theorem words_eq : certificate.words = (List.range 7100).map rows.get := by
  have e : certificate.words = rowsFrom 0 3312 ++ (rowsFrom 3312 632 ++ (rowsFrom 3944 632 ++ (rowsFrom 4576 632 ++
    (rowsFrom 5208 632 ++ (rowsFrom 5840 632 ++ (rowsFrom 6472 628 ++ [])))))) := rfl
  rw [e, List.append_nil, rows_join 5840 _ _ _ rfl, rows_join 5208 _ _ _ rfl, rows_join 4576 _ _ _ rfl,
    rows_join 3944 _ _ _ rfl, rows_join 3312 _ _ _ rfl, rows_join 0 _ _ _ rfl, rowsFrom, List.range_eq_range']

theorem row_eq (w : ℕ) : certificate.row w = store.row w := by
  have k (x : ℕ) : certificate.kindOf (kind x) = (store.mult x, (store.exp x : ℤ)) := by
    have lt : kind x < 256 := Nat.lt_succ_of_le Nat.and_le_right
    change ((List.range 256).map fun i => (field 10 store.mults i, (field 4 store.exps i : ℤ))).getD (kind x) (0, 0) = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range lt]
    rfl
  have t (x : ℕ) : certificate.term x = store.term x := by
    change Term.mk (certificate.kindOf (kind x)).1 (certificate.kindOf (kind x)).2 _ _ = _
    rw [k]
    rfl
  exact congrArg (Row.mk (factor w)) (List.map_congr_left fun x _ => t x)

theorem first_eq : sheet.first = 1349 := certificate.first_eq

theorem row_at {i : ℕ} (l : i < 7100) : sheet.rows[i]? = some (store.row (rows.get i)) := by
  change (certificate.words.map certificate.row)[i]? = _
  rw [words_eq, List.map_map, List.getElem?_map, List.getElem?_range l]
  exact congrArg some (row_eq _)

theorem sheetRows : store.Rows sheet where
  pos := by decide +kernel
  first := first_eq
  row i l := row_at (by
    have a : store.stop = 8449 := rfl
    have b : store.first = 1349 := rfl
    omega)
  tidy := Trie.all_get Checks.rowsTidy
  forms := Trie.all_get Checks.formsTidy

theorem tested : store.Tested sheet where
  toCatalog := catalog
  toRows := sheetRows
  marked f hf := below_iff.mp (Checks.marks f f.zero_le hf)
  dead := Checks.dead
  pairs a ha h hh := by
    have cases : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ 4 ≤ a ∧ a < 23 ∨ 23 ≤ a := by omega
    rcases cases with rfl | rfl | rfl | rfl | ⟨l, r⟩ | l
    · exact (((Checks.empty0.trans Checks.empty1).trans Checks.empty2).trans (Checks.empty3.trans Checks.empty4)) h
        h.zero_le (catalog.bounded hh).2.1
    · exact Checks.one h h.zero_le (hh.trans_le (show field 10 store.bounds 1 ≤ 197 by decide +kernel))
    · exact Checks.two h h.zero_le (hh.trans_le (show field 10 store.bounds 2 ≤ 65 by decide +kernel))
    · exact Checks.three h h.zero_le (hh.trans_le (show field 10 store.bounds 3 ≤ 65 by decide +kernel))
    · exact below_iff.mp (Checks.more a l r) h hh
    · exact below_iff.mp (Checks.most a l ha) h hh
  starts i := Checks.starts i i.zero_le
  matches' j := ((Checks.matches0.trans Checks.matches1).trans Checks.matches2) j j.zero_le
  coordinates := rfl
  small := ⟨by decide, by decide +kernel, by decide +kernel⟩
  shapes j := Checks.coordinates j j.zero_le
  out j := by
    change ((List.range 411).map fun j =>
      (((field 24 store.outs j >>> 14 : ℕ) : ℤ) - 16, Store.spot (field 24 store.outs j))).getD j (0, 0) = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.isLt]
    rfl

/-! ## The shapes -/

theorem increasing : below 410 (fun j => Nat.ble (Nat.succ (field 10 store.list j)) (field 10 store.list (Nat.succ j))) =
    true := by decide +kernel

theorem list_lt {i j : ℕ} (l : i < j) (h : j < 411) : field 10 store.list i < field 10 store.list j := by
  induction j with
  | zero => exact (Nat.not_lt_zero i l).elim
  | succ j ih =>
    have s := Nat.ble_eq.mp (below_iff.mp increasing j (by omega))
    rcases Nat.lt_succ_iff_lt_or_eq.mp l with l | rfl
    · exact (ih l (by omega)).trans s
    · exact s

/-- The 411 shapes are different. -/
theorem list_injective : Function.Injective table.coord := by
  intro i j e
  have e : field 10 store.list i = field 10 store.list j := by
    rw [← (Store.coord_eq tested i).2.2.2, ← (Store.coord_eq tested j).2.2.2]
    exact congrArg (fun I : Index Shapes => store.code I.val) e
  rcases lt_trichotomy i j with l | l | l
  · exact absurd e (list_lt l j.isLt).ne
  · exact l
  · exact absurd e (list_lt l i.isLt).ne'

/-! ## The constants -/

theorem root : rootCheck price table.grid.c = true := by
  have z : costs.z 0 0 = 19493723513559 := by decide +kernel
  change rootCheck price (Costs.unit (costs.z 0 0)) = true
  rw [z, rootCheck, decide_eq_true_eq]
  unfold Costs.unit price
  norm_num

theorem constants_eq (c : Certificate) : c.sheet.constants =
    (List.range c.table.constants).map fun i => c.table.value (1 + c.table.coordinates + i) := rfl

theorem letter_of {d a : Tree} {i : ℕ} (e : store.cell d a = some i) :
    store.letter (store.code (children d)) (store.code (children a)) = i + 1 := by
  cases c : store.letter (store.code (children d)) (store.code (children a)) with
  | zero =>
    rw [Store.cell, c] at e
    cases e
  | succ k =>
    rw [Store.cell, c] at e
    rw [Option.some.inj e]

/-- Each constant is at most the entry of the grid for its two letters. -/
theorem grid_prices : rootCheck price table.grid.c = true ∧ ∀ d a i, table.claims.cell d a = some i →
    ∃ k, table.sheet.constants[i]? = some k ∧ table.grid.Quote price 7 8 d a ((k : ℚ) / table.sheet.scale) := by
  refine ⟨root, fun d a i e => ?_⟩
  obtain ⟨lt, q⟩ := Costs.letter_ok catalog
    (fun a ha => below_iff.mp (Checks.grid a a.zero_le ha)) (Nat.eq_of_beq_eq_true Checks.base)
    (fun d => Checks.quotes d d.zero_le) (letter_of e)
  refine ⟨_, ?_, q⟩
  change certificate.sheet.constants[i]? = _
  have m : certificate.table.constants = 937 := by decide +kernel
  rw [constants_eq, List.getElem?_map, List.getElem?_range (m ▸ lt)]
  have n : certificate.table.coordinates = 411 := by decide +kernel
  have a : 1 + certificate.table.coordinates + i = 411 + (i + 1) := by omega
  exact congrArg (fun k => some (certificate.table.value k)) a

end
end Growth1324.Lower.ForestTable
