module

public import Growth1324.Lower.Markers.Cells.MarkerTables
public import Growth1324.Lower.Analytic.Labels.Division.SignedDivision

/-! # The division of `SCell` is the checked signed division

`Growth1324.Lower.Markers.Cells.MarkerTables` already defines signed division on `SCell` and proves
it sound. Nothing is redefined here. `div_cell` identifies the two operations on all cells,
so a table may be evaluated with either one. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith
noncomputable section

variable {q : ℕ} {a b : SCell q} {r s : ℝ}

theorem safe_cell : b.Safe ↔ b.cell.Safe := Iff.rfl

/-- Field for field, with no premise. In particular it holds on every safe divisor. -/
theorem div_cell (a b : SCell q) : (a/b).cell = a.cell.divideSigned b.cell := by
  change SCell.cell (if 0 < b.cell.lo then (⟨a.cell/b.cell⟩ : SCell q)
    else ⟨(-a.cell)/(-b.cell)⟩) = _
  by_cases h : 0 < b.cell.lo
  · rw [ite_eq_left h,Compact.Cell.divideSigned_pos h]
  rw [ite_eq_right h,Compact.Cell.divideSigned_neg h]

/-- On a safe divisor the quotient is the library's own: direct if positive, of both negated cells
if negative. A cell that holds a real number cannot satisfy both conditions. -/
theorem div_safe (d : b.Safe) :
    (0 < b.cell.lo ∧ (a/b).cell = a.cell/b.cell) ∨
      (b.cell.hi < 0 ∧ (a/b).cell = (-a.cell)/(-b.cell)) := by
  rw [div_cell]
  by_cases h : 0 < b.cell.lo
  · exact Or.inl ⟨h,Compact.Cell.divideSigned_pos h⟩
  exact Or.inr ⟨Or.resolve_left d h,Compact.Cell.divideSigned_neg h⟩

theorem div_flag (a b : SCell q) :
    (a/b).cell.ok = true ↔ a.cell.ok = true ∧ b.cell.ok = true ∧ b.Safe := by
  rw [div_cell]
  exact Compact.Cell.divideSigned_ok

/-- `SCell` division refuses a divisor that touches or straddles zero. -/
theorem div_touch (l : b.cell.lo ≤ 0) (u : 0 ≤ b.cell.hi) : (a/b).cell.ok = false := by
  rw [div_cell]
  exact Compact.Cell.divideSigned_touch l u

/-- Soundness again, from `Bound.divideSigned` and not from `cellSound`. -/
theorem div_sound (d : b.Safe) (h : Holds a r) (k : Holds b s) : Holds (a/b) (r/s) := by
  have h' : Spatial.Bound a.cell r := h
  have k' : Spatial.Bound b.cell s := k
  change Spatial.Bound (a/b).cell (r/s)
  rw [div_cell]
  exact h'.divideSigned k' d

/-- The flag form for `SCell`. No guard is an input, and nonvanishing is a conclusion. -/
theorem div_checked (h : Holds a r) (k : Holds b s) (v : (a/b).cell.ok = true) :
    Holds (a/b) (r/s) ∧ s ≠ 0 := by
  have k' : Spatial.Bound b.cell s := k
  have d := ((div_flag a b).mp v).2.2
  exact ⟨div_sound d h k,k'.mem.ne d⟩

end
end Domino.Motif.Eight.Arith
