module

public import Growth1324.Lower.ForestTable.Reader
public import Growth1324.Lower.ForestTable.Tests

@[expose] public section

/-!
# The numbers of the table

Each constant is computed from the file `data/lower-table.txt` when this module is compiled, see `Reader`. No proof
relies on how it is computed.
-/

namespace Growth1324.Lower.ForestTable
open ProductRows

/-- The powers of 7033/10000 in units of 2 ^ (-36), rounded down. -/
def powers (e : ℤ) : ℕ :=
  if 0 ≤ e then 2 ^ 36 * 7033 ^ e.toNat / 10000 ^ e.toNat else 2 ^ 36 * 10000 ^ (-e).toNat / 7033 ^ (-e).toNat

noncomputable def forms : Trie := table% "forms"
noncomputable def rows : Trie := table% "rows"
noncomputable def marks : Trie := table% "marks"
noncomputable def rests : Trie := table% "rests"
noncomputable def rests' : Trie := table% "rests'"
noncomputable def peels : Trie := table% "peels"
noncomputable def aligned : Trie := table% "aligned"
noncomputable def letters : Trie := table% "letters"

/-- The tables of the forests, of the claims and of the rows. -/
noncomputable def store : Store where
  heads := table% "heads"
  tails := table% "tails"
  starts := table% "starts"
  cells := table% "cells"
  lengths := table% "lengths"
  flats := table% "flats"
  bounds := table% "bounds"
  slots := table% "slots"
  marks := marks
  forms := forms
  rests := rests
  rests' := rests'
  peels := peels
  restarts := table% "restarts"
  firsts := table% "firsts"
  fulls := table% "fulls"
  aligned := aligned
  letters := letters
  list := table% "list"
  coordinates := table% "coordinates"
  first := table% "first"
  stop := table% "size"
  rows := rows
  mults := table% "mults"
  exps := table% "exps"
  inverse := table% "inverse"
  inverse' := table% "inverse'"
  origin := table% "origin"
  outs := table% "outs"

/-- The grid. -/
noncomputable def costs : Costs where
  pairs := table% "pairs"
  cuts := table% "cuts"
  rules := table% "rules"

/-! ## The rows with their loads -/

/-- The rows from the number a on. -/
noncomputable def rowsFrom (a n : ℕ) : List ℕ := (List.range' a n).map rows.get

noncomputable def part0 : Part := ⟨rowsFrom (table% "start 0") (table% "size 0"), table% "paid 0", table% "allowed 0"⟩
noncomputable def part1 : Part := ⟨rowsFrom (table% "start 1") (table% "size 1"), table% "paid 1", table% "allowed 1"⟩
noncomputable def part2 : Part := ⟨rowsFrom (table% "start 2") (table% "size 2"), table% "paid 2", table% "allowed 2"⟩
noncomputable def part3 : Part := ⟨rowsFrom (table% "start 3") (table% "size 3"), table% "paid 3", table% "allowed 3"⟩
noncomputable def part4 : Part := ⟨rowsFrom (table% "start 4") (table% "size 4"), table% "paid 4", table% "allowed 4"⟩
noncomputable def part5 : Part := ⟨rowsFrom (table% "start 5") (table% "size 5"), table% "paid 5", table% "allowed 5"⟩

noncomputable def certificate : Certificate where
  table :=
    { coordinates := table% "coordinates"
      constants := table% "constants"
      fixed := table% "fixed"
      values := table% "values"
      coefficients := table% "coefficients"
      loads := table% "loads" }
  loss := table% "loss"
  power := powers
  kinds := (List.range 256).map fun i => (field 10 store.mults i, (field 4 store.exps i : ℤ))
  fixedRows := rowsFrom 0 (table% "fixed")
  parts := [part0, part1, part2, part3, part4, part5]
  outputs := (List.range (table% "coordinates")).map fun j =>
    (((field 24 store.outs j >>> 14 : ℕ) : ℤ) - 16, Store.spot (field 24 store.outs j))
  demands := table% "demands"

end Growth1324.Lower.ForestTable
