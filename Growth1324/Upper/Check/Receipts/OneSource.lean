import Growth1324.Upper.Check.Rows.Batches.BatchReceipt
import Growth1324.Upper.Check.Walks.WalkPacket

/-! One literal source for the two checked decks, the block plans and the transfer.
All dependent dimensions are fixed before the rational views are formed. -/
namespace Unified
open Assembly RowSource

structure Side (D : Tier 16796) where
  r : ℕ
  g : ℕ
  a : ℕ
  e : ℕ
  R : Fin 8 → Fin D.l → FreeRound.Vec
  readLayout : ReadZ.Layout D
  constants : BlockZ.TablesZ D
  words : ReadZ.Words D
  mode : Bool

def data {D : Tier 16796} (s : Side D) : BlockZ.Data D :=
  ⟨s.r,s.g,s.a,s.e,s.R,fun i j => dyad s.readLayout.f (s.readLayout.F i j)⟩

/-- Natural indices are retained for the total functions in Transfer.
The copy plan restricts them to the finite address spaces. -/
structure Move where
  m : ℕ
  layout : CopyZ.Layout m
  z : Fin 16796 → Fin m → ℚ
  dest : ℕ → ℕ → ℤ
  label : ℕ → ℤ

def transfer (c : Move) : Coefficient.Transfer 16796 :=
  ⟨c.m,fun i => dyad c.layout.h (c.layout.H i),dyad c.layout.e c.layout.V,c.z,
    fun i j => CopyZ.value c.layout.g (c.dest i j),fun i => CopyZ.value c.layout.g (c.label i)⟩

structure Packet where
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
  decks : Bool → Deck 16796
  side : (t : Bool) → Side (tier (decks t))
  values : (i : Fin 392348) → BlockZ.Input (tier (decks (p.coarse i.val)))
  policy : Bool → Coefficient.Policy
  move : Move

variable (p : Packet)

def numbered : PayWalk.Numbered :=
  ⟨p.q,p.gauge,p.features,p.tree,p.h,p.out,p.label,p.tags,p.freeGauge,p.free,p.d,p.p,
    p.strict,p.u,p.decks,fun i => BlockZ.block _ (data (p.side (p.p.coarse i.val))) (p.values i),
    p.policy,fun t => BlockZ.expansion _ (data (p.side t)),transfer p.move⟩

def bundle := PayWalk.bundle (numbered p)
def input := RowSource.input (bundle p)

def blocks : BlockZ.PlanZ (input p) :=
  ⟨fun t => data (p.side t),fun t => (p.side t).constants,p.values⟩

def reads : ReadZ.PlanR (blocks p) :=
  ⟨fun t => (p.side t).readLayout,fun t => (p.side t).words,fun t => (p.side t).mode⟩

def copies : CopyZ.PlanC (input p) :=
  ⟨p.move.layout,fun i s => p.move.dest i.val s.val,fun l => p.move.label l.val⟩

theorem row (i : Fin 392348) :
    (input p).data.rows i =
      BlockZ.block _ ((blocks p).data ((input p).data.p.coarse i)) ((blocks p).values i) := rfl

theorem readBinds : ReadZ.Binds (blocks p) (reads p) :=
  ⟨⟨fun _ => rfl,fun i _ => row p i⟩,fun _ => rfl⟩

theorem copyBinds : CopyZ.Binds (copies p) :=
  ⟨⟨rfl,rfl⟩,fun _ _ _ => rfl,fun _ _ => rfl⟩

theorem structural :
    (input p).data.e = SiteIndex.numbering ∧
    (∀ t, SliceGuard.Aligned ((input p).data.tiers t)) ∧
    ReadZ.Binds (blocks p) (reads p) ∧ CopyZ.Binds (copies p) :=
  ⟨rfl,RowSource.both (bundle p),readBinds p,copyBinds p⟩

end Unified
