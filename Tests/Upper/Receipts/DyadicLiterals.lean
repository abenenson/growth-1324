import Growth1324.Upper.Check.Receipts.IntegerScales

/-! Optional checks against separately written dyadic literals. These compare
the underlying coefficients, never the packed images. The packet constructor
itself needs no second set of literals. -/
namespace Unified
open Assembly Coefficient

abbrev Line := Field → Literal

def lineOK (a : Line) (s : ℕ) (v : FreeRound.Vec) :=
  PayCheck.every fun j => matchesAt (a j) s (v j)

theorem line_iff (a : Line) (s : ℕ) (v : FreeRound.Vec) :
    lineOK a s v = true ↔ (fun j => denotes (a j)) = dyad s v := by
  rw [lineOK,PayCheck.all_sites,funext_iff]
  exact forall_congr' fun j => matches_iff _ _ _

structure BlockSource (D : Tier 16796) where
  coarse : Bool
  code : Fin 8 → ℤ
  X : Col D.k → Literal
  B : Fin D.l → Literal
  G : Literal

variable {D : Tier 16796} (s : Side D) (x : BlockZ.Input D) (b : BlockSource D)

def view : Block D :=
  ⟨b.coarse,b.code,fun j => denotes (b.X j),fun j => denotes (b.B j),denotes b.G⟩

def rowOK :=
  decide (b.coarse = x.coarse ∧ (∀ i, b.code i = x.code i) ∧
    (∀ j, matchesAt (b.X j) (s.r+1) (x.X j) = true) ∧
    (∀ j, matchesAt (b.B j) s.a (x.B j) = true) ∧ matchesAt b.G s.g x.G = true)

theorem row_iff : rowOK s x b = true ↔ view b = BlockZ.block D (data s) x := by
  rw [rowOK,decide_eq_true_eq,view,BlockZ.block,Block.mk.injEq]
  simp only [funext_iff,matches_iff]
  rfl

structure Literals (p : Packet) where
  F : (t : Bool) → Fin 8 → Fin (p.decks t).l → Line
  R : (t : Bool) → Fin 8 → Fin (p.decks t).l → Line
  block : (i : Fin 392348) → BlockSource (RowSource.tier (p.decks (p.p.coarse i)))
  H : Fin p.move.m → Line
  V : Line
  dest : Fin 392348 → Fin 8 → Literal
  label : Fin 6919 → Literal

variable (p : Packet) (w : Literals p)

/-- Only the same requested scalars and active rows as in the bindings. -/
def Aligned : Prop :=
  (∀ t i l, lineOK (w.F t i l) (p.side t).readLayout.f ((p.side t).readLayout.F i l) = true ∧
    lineOK (w.R t i l) (p.side t).e ((p.side t).R i l) = true) ∧
  (∀ i : Fin 392348, p.p.use i.val ≠ 0 → rowOK (p.side (p.p.coarse i.val)) (p.values i) (w.block i) = true) ∧
  (∀ i, lineOK (w.H i) p.move.layout.h (p.move.layout.H i) = true) ∧
  lineOK w.V p.move.layout.e p.move.layout.V = true ∧
  (∀ i s, CopyZ.requested p.p i s → matchesAt (w.dest i s) p.move.layout.g (p.move.dest i s) = true) ∧
  ∀ l, CopyZ.marked p.p l → matchesAt (w.label l) p.move.layout.g (p.move.label l) = true

def Agrees : Prop :=
  (∀ t i l, (fun j => denotes (w.F t i l j)) = ((input p).expansion t).F i l ∧
    (fun j => denotes (w.R t i l j)) = ((input p).expansion t).R i l) ∧
  (∀ i : Fin 392348, p.p.use i.val ≠ 0 → view (w.block i) = (input p).data.rows i) ∧
  (∀ i, (fun j => denotes (w.H i j)) = (input p).transfer.H i) ∧
  (fun j => denotes (w.V j)) = (input p).transfer.V ∧
  (∀ i s, CopyZ.requested p.p i s → denotes (w.dest i s) = (input p).transfer.dest i s) ∧
  ∀ l, CopyZ.marked p.p l → denotes (w.label l) = (input p).transfer.label l

theorem literal_iff : Aligned p w ↔ Agrees p w := by
  simp only [Aligned,line_iff,row_iff,matches_iff]
  rfl

end Unified
