import Growth1324.Upper.Check.Rows.Tables.RowTable

/-! Build both tiers before any dependent data. A packet has no external
tier argument. A slot check reads one row and one selector tuple. A budget check uses the row's two budget selectors. -/
namespace RowSource
open Assembly Signed Sharded Folded.Order.Arithmetic BoundaryParts

structure Bundle where
  n : ℕ
  e : Contour.Site ≃ Fin n
  q : ExactGap.Weights
  gauge : Contour.State → ℕ
  features : Contour.Site → List ℕ
  tree : Folded.Order.Tree
  h : Graph.Word → ℤ
  out : ℕ → ℕ → FreeRound.Vec
  label : ℕ → FreeRound.Vec
  tags : Graph.Word → List ℕ
  freeGauge : Graph.Word → ℤ
  free : FreeRound.MapF
  d : Graph.Binding.Tables
  p : Graph.Binding.Mask.Plan
  strict : Bool
  u : CopiesInt
  decks : Bool → Deck n
  rows : (i : Fin 392348) → Block (tier (decks (p.coarse i.val)))
  policy : Bool → Coefficient.Policy
  expansion : (b : Bool) → Coefficient.Expansion (tier (decks b))
  transfer : Coefficient.Transfer n

def input (b : Bundle) : Input :=
  ⟨⟨b.n,b.e,b.q,b.gauge,b.features,b.tree,b.h,b.out,b.label,b.tags,b.freeGauge,b.free,
    b.d,b.p,b.strict,b.u,fun t => tier (b.decks t),b.rows⟩,b.policy,b.expansion,b.transfer⟩
/-- Both tiers constructed from the decks share the same four sources across all lanes of each row. -/
theorem both (b : Bundle) : ∀ t, SliceGuard.Aligned ((input b).data.tiers t) :=
  fun t => alignment (b.decks t)

variable {n : ℕ} (D : Deck n) (v : Hoist.Features n) (M : Hoist.Matrix (tier D))

def slot (dots : Fin D.m → Fin n → Fin 8 → ℤ × ℤ) (limit : ℕ) (z : Reserve n) (l : Fin D.m) : Bool :=
  let a := fetch D z
  let p := a.picks.get l
  let s := edgeAt a p
  let x := D.X z (D.idx l)
  SliceGuard.near (closeAt a p) s (dots l z.2 z.1)
    (Folded.Order.digit D.pack (D.word z.2) (Folded.Order.index D.pack l.val z.1)) x &&
    (position D.m D.pack.a D.pack.w l.val s.sumWord a.square &&
      field limit l.val x a.square)

theorem slot_eq (limit : ℕ) (z : Reserve n) (l : Fin D.m) :
    slot D (Hoist.dots (tier D) v M) limit z l = SliceGuard.slot (tier D) v M limit z l := by
  obtain ⟨r,s⟩ := physical D z l
  dsimp only [SliceGuard.slot]
  erw [r,s]
  rfl

def onSlot : Fin (n*8*D.m) → Bool :=
  via (tier D) (rankSlot (tier D)).symm (slot D (Hoist.dots (tier D) v M) (2^D.w))

def onBudget (upper : Fin n → Fin 8 → ℤ) (p : Pattern) (i : Fin (n*8)) : Bool :=
  let a := D.table.get i
  let z := (rankRow n).symm i
  let s := 30+D.pack.a
  SliceGuard.ceilPair D.t (budget a) (upper z.2 z.1)
    (Folded.Order.digit D.pack (D.word z.2) (Folded.Order.index D.pack (2*D.m) z.1))
    (fun y => whole s D.m p a.square && compareSquare a.square s D.m y)

theorem budget_eq (p : Pattern) (i : Fin (n*8)) :
    onBudget D (Hoist.upper (tier D) v) p i = SliceGuard.onRow (tier D) v p i := by
  have h : fetch D ((rankRow n).symm i) = D.table.get i := by
    rw [fetch,Equiv.apply_symm_apply]
  unfold SliceGuard.onRow SliceGuard.row
  dsimp only
  rw [show (tier D).rows ((rankRow n).symm i) = budget (D.table.get i) from congrArg budget h]
  rfl

/-- Dispatch and prepare each closure outside the range tree. -/
def sourceRun (j : ℕ) := window (testSource D) j

def slotRun (j : ℕ) :=
  let T := tier D
  window (via T (rankSlot T).symm (slot D (Hoist.dots T v M) (2^D.w))) j

def budgetRun (j : ℕ) :=
  let T := tier D
  window (onBudget D (Hoist.upper T v) (pattern T)) j

end RowSource
