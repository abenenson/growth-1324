import Growth1324.Upper.Check.Payments.Columns.ColumnBlocks
import Growth1324.Upper.Check.Walks.SitePayments
import Growth1324.Upper.Check.Basis.BasisTest

/-! The column premise of every payment, `PaySite.pre`, from columns checked in blocks, and the
same step for a packed basis column. -/
namespace PayBlocks
open PayPack Packed

/-- A column with some list of accepted blocks and its joining check. -/
def Split (s n : ℕ) (β : ℤ) (f : Packed.Vec) (c : Cell) : Prop :=
  ∃ l : Plan, Parts s β f c.1 0 l ∧ joinOK s n β c l = true

/-- 78 columns in blocks, two unit words and the count give the check of all columns. -/
theorem group_of_blocks {n : ℕ} (C : PayShare.Columns) (f g : Fin n → FreeRound.Vec)
    (wide : PayShift.ones 480 n C.wide = true) (thin : PayShift.ones 152 n C.thin = true)
    (phiWide : ∀ j : Fin 26, Split 480 n offset (fun i => extend f i j) (C.phiWide j))
    (phiThin : ∀ j : Fin 26, Split 152 n offset (fun i => extend f i j) (C.phiThin j))
    (psi : ∀ j : Fin 26, Split 480 n gapOffset (fun i => extend g i j) (C.psi j))
    (count : countOK = true) : PayShare.group C f g = true := by
  simp only [PayShare.group,Bool.and_eq_true,PayCheck.all_sites]
  refine ⟨⟨wide,thin⟩,fun j => ?_,fun j => ?_,fun j => ?_,count⟩
  · obtain ⟨l,h,ok⟩ := phiWide j
    exact column_of_blocks 480 offset f C.phiWide j l h ok
  · obtain ⟨l,h,ok⟩ := phiThin j
    exact column_of_blocks 152 offset f C.phiThin j l h ok
  · obtain ⟨l,h,ok⟩ := psi j
    exact column_of_blocks 480 gapOffset g C.psi j l h ok

theorem pre_of_blocks (x : Sharded.Input) (T : PayTab.TreeCache x) (C : PayShare.Columns)
    (wide : PayShift.ones 480 x.data.n C.wide = true)
    (thin : PayShift.ones 152 x.data.n C.thin = true)
    (phiWide : ∀ j : Fin 26,
      Split 480 x.data.n offset (fun i => extend (PayTab.signed x T) i j) (C.phiWide j))
    (phiThin : ∀ j : Fin 26,
      Split 152 x.data.n offset (fun i => extend (PayTab.signed x T) i j) (C.phiThin j))
    (psi : ∀ j : Fin 26,
      Split 480 x.data.n gapOffset (fun i => extend (PaySite.psi x T) i j) (C.psi j))
    (count : countOK = true) : PaySite.pre x T C = true :=
  group_of_blocks C _ _ wide thin phiWide phiThin psi count

/-- A basis column in blocks. The cell `t` may be a stored word or the shifted mix itself. -/
theorem basis_of_blocks {n : ℕ} (C : PayShare.Columns) (β : ℤ) (v : FreeRound.Vec)
    (g : Fin n → ℤ) (t : Cell) (l : Plan)
    (h : Parts 152 β (BasisZ.extendZ g) t.1 0 l) (ok : cellOK 152 n t l = true)
    (cmp : BasisPack.compareCell 152 β C.thin (PayPack.mix C.thin offset C.phiThin v) t = true) :
    BasisZ.column C β v g = true := by
  rw [BasisZ.column,BasisPack.check,← cell_of_blocks h ok]
  exact cmp

end PayBlocks
