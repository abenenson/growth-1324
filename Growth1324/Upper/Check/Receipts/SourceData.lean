import Growth1324.Upper.Check.Numbering.ExternalLists
import Growth1324.Upper.Check.Receipts.Evidence
import Growth1324.Upper.Check.Basis.ReserveTest
import Growth1324.Upper.Check.Walks.WalkPacket
import Growth1324.Upper.Check.Receipts.Receipts
import Growth1324.Upper.Check.Basis.BasisTest

/-! Literal integer inputs for a single dependent packet. Shape data carry
no embeddings, inverse proofs or site equivalence. -/
namespace Intake
open Assembly

structure SheetData (s : Shape) where
  pack : Folded.Order.Plan
  A : Col s.k → Col s.k → ℤ
  H : Fin s.r → Col s.k → ℤ
  Z : Fin s.r → Col s.k → ℤ
  a : Col s.k → ℤ
  dual : Col s.k → ℤ
  z : ℕ
  X : Signed.Reserve 16796 → Lane s.r s.k → ℤ
  word : Fin 16796 → ℕ
  t : ℕ
  w : ℕ
  c : Fin 8 → FreeRound.Vec
  row : Fin (16796*8) → RowSource.Row s.m t
  basis : BasisZ.Tables 16796 s.l

def sheet {s : Shape} (x : SheetData s) (ok : s.valid = true) : Gauge.Sheet :=
  ⟨s.k,s.r,s.m,s.l,s.pick (Bool.and_eq_true_iff.mp ok).1,
    s.idx (Bool.and_eq_true_iff.mp ok).2,x.pack,x.A,x.H,x.Z,x.a,x.dual,x.z,
    x.X,x.word,x.t,x.w,x.c,Vector.ofFn x.row,x.basis⟩

abbrev Key (s : Shape) := Col s.k ⊕ Unit ⊕ Fin s.l

structure SideData (s : Shape) where
  r : ℕ
  g : ℕ
  a : ℕ
  h : ℕ
  inv : Fin 26 → Option (Fin s.k)
  t : ℕ
  wc : ℤ
  cap : Key s → ℤ
  C : Fin 8 → Key s → ℤ
  u : ℕ
  b : ℕ
  H : Col s.k → ℤ
  readT : ℕ
  readW : ℤ
  readC : Fin 8 → (Fin s.k ⊕ Fin s.l) → ℤ
  mode : Bool

def layout {s : Shape} (x : SheetData s) (y : SideData s) (ok : s.valid = true) :
    Gauge.Layout (sheet x ok) :=
  ⟨y.r,y.g,y.a,y.h,y.inv,⟨y.t,y.wc,y.cap,y.C,y.u,y.b,y.H⟩,
    ⟨y.readT,y.readW,y.readC⟩,y.mode⟩

structure RowData (s : Shape) where
  X : Col s.k → ℤ
  G : ℤ
  B : Fin s.l → ℤ
  coarse : Bool
  code : Fin 8 → ℤ

def row {s : Shape} (x : SheetData s) (r : RowData s) (ok : s.valid = true) :
    BlockZ.Input (RowSource.tier (Gauge.deck (sheet x ok))) :=
  ⟨r.X,r.G,r.B,r.coarse,r.code⟩

/-- One source for both clients. The feature file uses canonical row numbers.
The graph, state and packed lookup interfaces remain total as in the base. -/
structure Source where
  n : ℕ
  shapes : Bool → Shape
  data : (t : Bool) → SheetData (shapes t)
  sides : (t : Bool) → SideData (shapes t)
  q : ExactGap.Weights
  gauge : Contour.State → ℕ
  features : Fin 16796 → List ℕ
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
  values : (i : Fin 392348) → RowData (shapes (p.coarse i.val))
  policy : Bool → Coefficient.Policy
  move : Unified.Move

namespace Source
variable (x : Source)

def indexOK := decide (x.n = 16796 ∧ ∀ t, (x.shapes t).valid = true)

theorem valid (h : x.indexOK = true) (t : Bool) : (x.shapes t).valid = true :=
  (of_decide_eq_true h).2 t

def gaugePacket (h : x.indexOK = true) : Gauge.Packet :=
  ⟨x.q,x.gauge,fun i => x.features (SiteIndex.rank i),x.tree,x.h,x.out,x.label,x.tags,
    x.freeGauge,x.free,x.d,x.p,x.strict,x.u,fun t => sheet (x.data t) (x.valid h t),
    fun t => layout (x.data t) (x.sides t) (x.valid h t),
    fun i => row (x.data _) (x.values i) (x.valid h _),x.policy,x.move⟩

def packet (h : x.indexOK = true) : GlobalCheck.Packet :=
  (Gauge.input (x.gaugePacket h)).data

def decode : Option GlobalCheck.Packet :=
  if h : x.indexOK = true then some (x.packet h) else none

theorem decoded : x.decode.isSome = x.indexOK := by
  unfold decode
  split <;> simp_all

variable (h : x.indexOK = true)

theorem numbering : (x.packet h).n = x.n ∧ (x.packet h).e = SiteIndex.numbering :=
  ⟨(of_decide_eq_true h).1.symm,rfl⟩

theorem signed (i : Fin 16796) (j : Fin 26) :
    (GlobalCheck.payBook (x.packet h)).φ i j =
      ((x.features i)[j.val]?.getD 0 : ℤ) - 2^42 := by
  change ((x.features (SiteIndex.rank (SiteIndex.unrank i)))[j.val]?.getD 0 : ℤ) - 2^42 = _
  rw [SiteIndex.rankUnrank]

theorem select (t : Bool) (j : Fin (x.shapes t).k) :
    (((x.packet h).tiers t).pick j).val = (x.shapes t).atCol j := rfl

theorem place (t : Bool) (i : Fin (x.shapes t).m) :
    ((x.shapes t).flat (((x.packet h).tiers t).idx i)).val = (x.shapes t).atLane i :=
  (x.shapes t).readLane _ i

theorem recover (t : Bool) (j : Lane (x.shapes t).r (x.shapes t).k) :
    ((((x.packet h).tiers t).idx).symm j).val =
      (x.shapes t).atBack ((x.shapes t).flat j) := rfl

theorem reads (i : Fin 392348) :
    let t := x.p.coarse i.val
    let b := (x.packet h).rows i
    b.code = (x.values i).code ∧ b.coarse = (x.values i).coarse ∧
    b.x = dyad ((x.sides t).r+1) (x.values i).X ∧
    b.a = dyad (x.sides t).a (x.values i).B ∧
    b.g = ((x.values i).G : ℚ) / 2^(x.sides t).g :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem reserve (t : Bool) :
    let T := (x.data t).basis
    let D := (x.packet h).tiers t
    D.l = (x.shapes t).l ∧ BasisZ.Binds D T :=
  ⟨rfl,fun _ _ => rfl,fun _ _ => rfl⟩

end Source
end Intake
