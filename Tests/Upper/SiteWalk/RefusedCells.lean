import Growth1324.Upper.Check.SiteWalk.Cells.CellsField

/-! Presence of the weights and direct products of both tiers, and refusals of altered records. -/
namespace PacketFields
open Word22

/-! ### Presence -/

theorem coarse_weights_full : full128 coarseWeight 80 51 0 92 = true := by decide +kernel
theorem coarse_direct_full : full128 coarseDirect 80 92 0 92 = true := by decide +kernel
theorem fine_weights_full : full128 fineWeight 160 25 0 174 = true := by decide +kernel
theorem fine_direct_full : full128 fineDirect 160 174 0 174 = true := by decide +kernel

/-- A blank part has no stored record. -/
theorem blank_refused : full128 { fineWeight with parts := .leaf 0 } 160 25 0 1 = false := by
  decide +kernel

/-! ### Refusals

`d` is added to row `i`. Entry `j` starts at bit `128*j` for W, C and E, and `64*j` for A and Z. -/

def bend (f : ℕ → ℕ) (i d j : ℕ) : ℕ := if j = i then f j + d else f j

noncomputable def bentW (g : Rows) (i d : ℕ) : Rows := { g with W := bend g.W i d }
noncomputable def bentC (g : Rows) (i d : ℕ) : Rows := { g with C := bend g.C i d }
noncomputable def bentE (g : Rows) (i d : ℕ) : Rows := { g with E := bend g.E i d }
noncomputable def bentA (g : Rows) (i d : ℕ) : Rows := { g with A := bend g.A i d }
noncomputable def bentZ (g : Rows) (i d : ℕ) : Rows := { g with Z := bend g.Z i d }

/-- One weight raised by one, in the coarse lane 30 and in the fine lane 100. -/
theorem weight_cell_refused :
    cellOK (bentW coarseRows 30 (2^(128*7))) 10 12 40 7 30 7 = false ∧
      cellOK (bentW fineRows 100 (2^(128*7))) 20 14 40 8 100 7 = false := by
  constructor <;> decide +kernel

/-- One close product raised by one, in the first lane of each tier. -/
theorem close_cell_refused : cellOK (bentC coarseRows 0 1) 10 12 40 7 0 0 = false ∧
    cellOK (bentC fineRows 0 1) 20 14 40 8 0 0 = false := by
  constructor <;> decide +kernel

/-- One direct product raised by one, in the last lane of each tier. -/
theorem direct_cell_refused : cellOK (bentE coarseRows 91 1) 10 12 40 7 91 0 = false ∧
    cellOK (bentE fineRows 173 1) 20 14 40 8 173 0 = false := by
  constructor <;> decide +kernel

/-- One coefficient of `A` or of `Z` raised by one. -/
theorem coefficient_refused : cellOK (bentA fineRows 0 1) 20 14 40 8 0 0 = false ∧
    cellOK (bentZ fineRows 0 1) 20 14 40 8 0 0 = false := by
  constructor <;> decide +kernel

/-- With all weight rows set to zero words, fine cell (150,0) fails. -/
theorem absent_refused : cellOK { fineRows with W := fun _ => 0 } 20 14 40 8 150 0 = false := by
  decide +kernel

end PacketFields
