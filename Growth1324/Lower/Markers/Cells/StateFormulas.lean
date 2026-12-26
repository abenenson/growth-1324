module

public import Growth1324.Lower.Analytic.Endpoint.PromotedLabelModel

/-! # One set of state formulas for cells, jets, numbers and functions

Each formula below is written once over a type with the four operations. It is used at
directed cells and spatial jets on one side, and at real numbers and functions of the point
on the other. One lemma per formula then covers both the slices and the actual point. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith
open Forest

class Ops (α : Type) extends Add α, Sub α, Mul α, Div α, Zero α, One α

/-! The generic operations rank below every other instance. At real numbers, `+` and the rest
therefore stay the ordinary ones in all later statements. -/
attribute [instance 10] Ops.toAdd Ops.toSub Ops.toMul Ops.toDiv Ops.toZero Ops.toOne

/-- `rel a x` says that the computed object encloses the exact one. Only division has a guard. -/
structure Sound {α ρ : Type} [Ops α] [Ops ρ] (rel : α → ρ → Prop) (safe : α → Prop) : Prop where
  zero : rel 0 0
  one : rel 1 1
  add : ∀ {a b x y}, rel a x → rel b y → rel (a+b) (x+y)
  sub : ∀ {a b x y}, rel a x → rel b y → rel (a-b) (x-y)
  mul : ∀ {a b x y}, rel a x → rel b y → rel (a*b) (x*y)
  div : ∀ {a b x y}, safe b → rel a x → rel b y → rel (a/b) (x/y)

@[ext] structure Vec (α : Type) where
  empty : α
  single : α
  val : α
  l : α
  tree : α
  ll : α

structure VecRel {α ρ : Type} (rel : α → ρ → Prop) (a : Vec α) (A : Vec ρ) : Prop where
  empty : rel a.empty A.empty
  single : rel a.single A.single
  val : rel a.val A.val
  l : rel a.l A.l
  tree : rel a.tree A.tree
  ll : rel a.ll A.ll

section Formula
variable {α : Type} [Ops α]

namespace Vec
def zero : Vec α := ⟨0,0,0,0,0,0⟩
def unit : Vec α := ⟨1,0,1,0,0,0⟩
def plus (f g : Vec α) : Vec α :=
  ⟨f.empty+g.empty,f.single+g.single,f.val+g.val,f.l+g.l,f.tree+g.tree,f.ll+g.ll⟩
def scale (c : α) (f : Vec α) : Vec α :=
  ⟨c*f.empty,c*f.single,c*f.val,c*f.l,c*f.tree,c*f.ll⟩
def cat (f g : Vec α) : Vec α :=
  ⟨f.empty*g.empty,f.empty*g.single+f.single*g.empty,f.val*g.val,
    f.l*g.empty+f.val*g.l,f.tree*g.empty+f.val*g.tree,
    f.ll*g.empty+f.l*g.single+f.val*g.ll⟩
def restore (y t v : α) (W : Vec α) : Vec α :=
  ⟨W.empty,W.single+t*W.empty,v,W.l+t*v,W.tree+t*y*(W.l+t*v),W.ll+t*(W.l+t*v)⟩
def sum {ι : Type} (L : List ι) (V : ι → Vec α) : Vec α :=
  L.foldr (fun i a ↦ (V i).plus a) zero
end Vec

/-- Menu constants, including the derived ones, as elements of the arithmetic. -/
structure Coef (α : Type) where
  x : α
  y : α
  c : α
  d : α
  a : α
  i : α
  o : α
  h : α
  b : α
  ell : α
  m : α

/-- Prices of one local test, after multiplication by the test values. -/
structure Local (α : Type) where
  j : α
  e : α
  h : α
  b : α
  a : α
  i : α
  o : α

/-- The red functional at one marker and size. `div` is `H - cs` and may have either sign. -/
structure Red (α : Type) where
  dl : α
  dt : α
  dll : α
  cs : α
  div : α

def redOf (K : Coef α) (s t : α) : Red α :=
  let dt := t*(K.i*(1+s)+s*K.h*K.c/K.x)
  let dll := t*(K.o*(1+s)+s*K.b*K.d/K.x)
  let dl := t*(K.a+s*K.m)+t*(K.y*dt+dll)
  let cs := K.x*t*(1+1/s)
  ⟨dl,dt,dll,cs,1-t*(1+K.ell*s)-t*dl-cs⟩

def Red.J (k : Red α) (f : Vec α) : α := f.val+k.dl*f.l+k.dt*f.tree+k.dll*f.ll

def reroot (y t : α) (k : Red α) (b : α) (W : Vec α) : Vec α :=
  W.restore y t ((k.J W-k.cs*b)/k.div)

structure Shapes (α : Type) where
  pure : Vec α
  leaf : Vec α
  one : Vec α
  twig : Vec α
  two : Vec α

/-- `pv` is `pureValue s t` and `cv` is `cutValue s t`. -/
def shapesOf (y t pv cv : α) : Shapes α :=
  let p := Vec.unit.restore y t pv
  let l := p.scale t
  let o := l.restore y t (t*cv)
  ⟨p,l,o,((p.cat l).scale y).scale t,o.scale t⟩

def lastOf (K : Coef α) (w : Local α) (S : Shapes α) : Vec α :=
  (((Vec.unit.scale w.j).plus (S.leaf.scale (w.e*K.y))).plus
    (S.twig.scale (w.h*K.c))).plus (S.two.scale (w.b*K.d))

def wholeOf (K : Coef α) (w : Local α) (S : Shapes α) : Vec α :=
  (S.pure.cat ((Vec.unit.scale w.a).plus (S.leaf.scale (w.i*K.y)))).plus
    (S.one.cat (Vec.unit.scale w.o))

def upOf (K : Coef α) (t : α) (W E : Vec α) : Vec α := (W.scale K.x).plus (E.scale t)

/-! ## Exact labels -/

structure Trip (α : Type) where
  A : Vec α
  W : Vec α
  K : Vec α

/-- Everything one evaluation point has to provide. -/
structure Site (α : Type) where
  K : Coef α
  s : α
  t : α
  red : Red α
  shapes : Shapes α
  fullA : Vec α
  fullQ : Vec α
  /-- `anchored k c u T`, a number at the frozen size. -/
  anchor : Option ℕ → Bool → Forest → α
  /-- `lastPrices (uEvent c u)`. -/
  lastTest : Bool → Forest → Local α
  /-- `lastPrices (gate d)`. -/
  gateTest : ℕ → Local α
  /-- `wholePrices (labelObs k c u)`. -/
  wholeTest : Option ℕ → Bool → Forest → Local α
  /-- Chosen prices without a test. -/
  plain : Local α

variable (Z : Site α)

def joinStep (k : Option ℕ) (u : Forest) (W E : Vec α) : Trip α :=
  ⟨reroot Z.K.y Z.t Z.red (Z.anchor k false u) W,W,upOf Z.K Z.t W E⟩

def depthStep (d : ℕ) (Q : Vec α) : Trip α :=
  joinStep Z (some d) .nil ((Z.fullA.cat Q).scale Z.t)
    ((Z.fullA.cat (lastOf Z.K (Z.gateTest d) Z.shapes)).plus
      (wholeOf Z.K (Z.wholeTest (some d) false .nil) Z.shapes))

def depth : ℕ → Trip α
  | 0 => depthStep Z 0 Z.fullQ
  | d+1 => depthStep Z (d+1) (depth d).K

/-- Every exact state of a label. The recursion follows `exactModel`. -/
def states : Forest → Option ℕ → Trip α
  | .nil, none => ⟨Z.shapes.pure,Vec.unit,Vec.unit⟩
  | .nil, some d => depth Z d
  | .node c a, k => joinStep Z k (.node c a)
      (((states a k).A.cat (states c none).K).scale Z.t)
      (((states a k).A.cat (lastOf Z.K (Z.lastTest false c) Z.shapes)).plus
        (wholeOf Z.K (Z.wholeTest k false (.node c a)) Z.shapes))

/-! ## Coupled promoted labels -/

structure Block (α : Type) where
  t : α
  Q : Vec α
  R : Vec α
  Z : Vec α

namespace Block
variable (K : Coef α) (m : Block α)

def den (r : α) : α := 1-m.Q.empty-r*(K.x+m.Z.empty)
def valDen : α := 1-m.R.val*K.x
def mix (p : Vec α → α) : α := p m.Q+m.R.val*p m.Z
def e (B : Vec α) : α := B.empty/m.den K m.R.empty
def ke (B : Vec α) : α := (K.x+m.Z.empty)*m.e K B
def j (B : Vec α) : α :=
  (B.single+m.t*m.e K B*m.Q.empty+m.e K B*m.Q.single+
    m.R.empty*(m.e K B*m.Z.single+m.t*m.e K B*m.Z.empty)+m.R.single*m.ke K B)/
      m.den K m.R.empty
def kj (B : Vec α) : α :=
  K.x*m.j K B+m.e K B*m.Z.single+(m.j K B+m.t*m.e K B)*m.Z.empty
def v (B : Vec α) (a : α) : α := (B.val+a*m.mix Vec.val)/m.valDen K
def l (B : Vec α) (a : α) : α :=
  (B.l+m.R.l*m.ke K B+m.t*a*m.mix Vec.empty+a*m.mix Vec.l)/m.den K m.R.val
def tr (B : Vec α) (a : α) : α :=
  (B.tree+m.R.tree*m.ke K B+m.t*K.y*(m.l K B a+m.t*a)*m.mix Vec.empty+
    a*m.mix Vec.tree)/m.den K m.R.val
def two (B : Vec α) (a : α) : α :=
  (B.ll+m.R.ll*m.ke K B+m.R.l*m.kj K B+m.t*(m.l K B a+m.t*a)*m.mix Vec.empty+
    (m.l K B a+m.t*a)*m.mix Vec.single+a*m.mix Vec.ll)/m.den K m.R.val

/-- Coordinates of `Eight.Block.solve`, in the same order. -/
def solve (B : Vec α) (a : α) : Vec α :=
  ⟨m.e K B,m.j K B,m.v K B a,m.l K B a,m.tr K B a,m.two K B a⟩

def divisor (k : Red α) : α := k.div-k.J (m.solve K Vec.zero 1)
def rhs (k : Red α) (B : Vec α) (b : α) : α := k.J (m.solve K B 0)-k.cs*b
def away (k : Red α) (b : α) (B : Vec α) : Vec α :=
  m.solve K B (m.rhs K k B b/m.divisor K k)

/-- Four signed guards. They are properties of the computed objects. -/
structure Safe (safe : α → Prop) (k : Red α) : Prop where
  outer : safe (m.den K m.R.empty)
  value : safe (m.valDen K)
  inner : safe (m.den K m.R.val)
  det : safe (m.divisor K k)
end Block

def feedback : Option ℕ → Vec α
  | none => Z.shapes.pure.scale Z.t
  | some _ => Vec.zero

def blockOf (k : Option ℕ) : Block α :=
  ⟨Z.t,Z.fullQ.scale Z.t,feedback Z k,(lastOf Z.K Z.plain Z.shapes).scale Z.t⟩

/-- The common tail of `promoteModel` and of `gammaV`. -/
def core (k : Option ℕ) (b : α) (src v : Vec α) : Vec α :=
  let W := (blockOf Z k).away Z.K Z.red b src
  upOf Z.K Z.t W
    (((reroot Z.K.y Z.t Z.red b W).cat (lastOf Z.K Z.plain Z.shapes)).plus v)

def others (k : Option ℕ) (u : Forest) : List (Forest × Forest) :=
  match k with
  | none => (splits u).erase (u,.nil)
  | some _ => splits u

def known (k : Option ℕ) (a c : Forest) : Vec α :=
  (((states Z a k).A.cat (lastOf Z.K (Z.lastTest false c) Z.shapes)).plus
    (Vec.sum (splits (.node c a)) fun q ↦
      (states Z q.2 k).A.cat (lastOf Z.K (Z.lastTest true q.1) Z.shapes))).plus
    (wholeOf Z.K (Z.wholeTest k true (.node c a)) Z.shapes)

def source (k : Option ℕ) (a c : Forest) (get : Forest → Vec α) : Vec α :=
  ((states Z (.node c a) k).W.plus
    ((Vec.sum (others k (.node c a)) fun q ↦ (states Z q.2 k).A.cat (get q.1)).scale Z.t)).plus
    ((feedback Z k).cat ((known Z k a c).scale Z.t))

def promU : ℕ → Forest → Vec α
  | 0, _ => Vec.zero
  | _+1, .nil => Vec.zero
  | n+1, .node c a => core Z none (Z.anchor none true (.node c a))
      (source Z none a c (promU n)) (known Z none a c)

/-- Promoted row with its OUTER anchor replaced by `b`. The inner rows keep their own. -/
def rowAt (b : α) (d : ℕ) : Forest → Vec α
  | .nil => Vec.zero
  | .node c a => core Z (some d) b
      (source Z (some d) a c (promU Z (Checker.Direct.Cuts.nodes (.node c a)))) (known Z (some d) a c)

/-- The response to one unit of outer anchor: no source, no known vector. -/
def gammaOf : Vec α := core Z (some 0) 1 Vec.zero Vec.zero

end Formula

/-! ## One soundness lemma for each formula -/

section Proofs
variable {α ρ : Type} [Ops α] [Ops ρ] {rel : α → ρ → Prop} {safe : α → Prop}
  (H : Sound rel safe)

namespace Sound
include H
variable {f g : Vec α} {F G : Vec ρ}

theorem vzero : VecRel rel Vec.zero Vec.zero := ⟨H.zero,H.zero,H.zero,H.zero,H.zero,H.zero⟩
theorem vunit : VecRel rel Vec.unit Vec.unit := ⟨H.one,H.zero,H.one,H.zero,H.zero,H.zero⟩

theorem vplus (a : VecRel rel f F) (b : VecRel rel g G) : VecRel rel (f.plus g) (F.plus G) :=
  ⟨H.add a.empty b.empty,H.add a.single b.single,H.add a.val b.val,H.add a.l b.l,
    H.add a.tree b.tree,H.add a.ll b.ll⟩

theorem vscale {c : α} {C : ρ} (h : rel c C) (a : VecRel rel f F) :
    VecRel rel (f.scale c) (F.scale C) :=
  ⟨H.mul h a.empty,H.mul h a.single,H.mul h a.val,H.mul h a.l,H.mul h a.tree,H.mul h a.ll⟩

theorem vcat (a : VecRel rel f F) (b : VecRel rel g G) : VecRel rel (f.cat g) (F.cat G) :=
  ⟨H.mul a.empty b.empty,H.add (H.mul a.empty b.single) (H.mul a.single b.empty),
    H.mul a.val b.val,H.add (H.mul a.l b.empty) (H.mul a.val b.l),
    H.add (H.mul a.tree b.empty) (H.mul a.val b.tree),
    H.add (H.add (H.mul a.ll b.empty) (H.mul a.l b.single)) (H.mul a.val b.ll)⟩

theorem vrestore {y t v : α} {Y T V : ρ} (hy : rel y Y) (ht : rel t T) (hv : rel v V)
    (a : VecRel rel f F) : VecRel rel (f.restore y t v) (F.restore Y T V) := by
  have l := H.add a.l (H.mul ht hv)
  exact ⟨a.empty,H.add a.single (H.mul ht a.empty),hv,l,
    H.add a.tree (H.mul (H.mul ht hy) l),H.add a.ll (H.mul ht l)⟩

theorem vsum {ι : Type} (L : List ι) {V : ι → Vec α} {W : ι → Vec ρ}
    (h : ∀ i ∈ L, VecRel rel (V i) (W i)) : VecRel rel (Vec.sum L V) (Vec.sum L W) := by
  induction L with
  | nil => exact H.vzero
  | cons i L ih =>
    exact H.vplus (h i List.mem_cons_self) (ih fun j hj ↦ h j (List.mem_cons_of_mem i hj))
end Sound

structure CoefRel (k : Coef α) (K : Coef ρ) : Prop where
  x : rel k.x K.x
  y : rel k.y K.y
  c : rel k.c K.c
  d : rel k.d K.d
  a : rel k.a K.a
  i : rel k.i K.i
  o : rel k.o K.o
  h : rel k.h K.h
  b : rel k.b K.b
  ell : rel k.ell K.ell
  m : rel k.m K.m

structure LocalRel (w : Local α) (W : Local ρ) : Prop where
  j : rel w.j W.j
  e : rel w.e W.e
  h : rel w.h W.h
  b : rel w.b W.b
  a : rel w.a W.a
  i : rel w.i W.i
  o : rel w.o W.o

structure RedRel (k : Red α) (K : Red ρ) : Prop where
  dl : rel k.dl K.dl
  dt : rel k.dt K.dt
  dll : rel k.dll K.dll
  cs : rel k.cs K.cs
  div : rel k.div K.div

structure ShapesRel (s : Shapes α) (S : Shapes ρ) : Prop where
  pure : VecRel rel s.pure S.pure
  leaf : VecRel rel s.leaf S.leaf
  one : VecRel rel s.one S.one
  twig : VecRel rel s.twig S.twig
  two : VecRel rel s.two S.two

structure TripRel (p : Trip α) (P : Trip ρ) : Prop where
  A : VecRel rel p.A P.A
  W : VecRel rel p.W P.W
  K : VecRel rel p.K P.K

namespace Sound
include H

theorem redRel {k : Coef α} {K : Coef ρ} (h : CoefRel (rel := rel) k K) {s t : α} {S T : ρ}
    (hs : rel s S) (ht : rel t T) (gx : safe k.x) (gs : safe s) :
    RedRel (rel := rel) (redOf k s t) (redOf K S T) := by
  have p := H.add H.one hs
  have dt := H.mul ht (H.add (H.mul h.i p) (H.div gx (H.mul (H.mul hs h.h) h.c) h.x))
  have dll := H.mul ht (H.add (H.mul h.o p) (H.div gx (H.mul (H.mul hs h.b) h.d) h.x))
  have dl := H.add (H.mul ht (H.add h.a (H.mul hs h.m)))
    (H.mul ht (H.add (H.mul h.y dt) dll))
  have cs := H.mul (H.mul h.x ht) (H.add H.one (H.div gs H.one hs))
  exact ⟨dl,dt,dll,cs,
    H.sub (H.sub (H.sub H.one (H.mul ht (H.add H.one (H.mul h.ell hs)))) (H.mul ht dl)) cs⟩

variable {k : Red α} {K : Red ρ} {f : Vec α} {F : Vec ρ}

theorem jRel (h : RedRel (rel := rel) k K) (a : VecRel rel f F) : rel (k.J f) (K.J F) :=
  H.add (H.add (H.add a.val (H.mul h.dl a.l)) (H.mul h.dt a.tree)) (H.mul h.dll a.ll)

theorem rerootRel {y t b : α} {Y T B : ρ} (hy : rel y Y) (ht : rel t T) (hb : rel b B)
    (h : RedRel (rel := rel) k K) (g : safe k.div) (a : VecRel rel f F) :
    VecRel rel (reroot y t k b f) (reroot Y T K B F) :=
  H.vrestore hy ht (H.div g (H.sub (H.jRel h a) (H.mul h.cs hb)) h.div) a

theorem shapesRel {y t p c : α} {Y T V C : ρ} (hy : rel y Y) (ht : rel t T) (hp : rel p V)
    (hc : rel c C) : ShapesRel (rel := rel) (shapesOf y t p c) (shapesOf Y T V C) := by
  have a := H.vrestore hy ht hp H.vunit
  have l := H.vscale ht a
  have o := H.vrestore hy ht (H.mul ht hc) l
  exact ⟨a,l,o,H.vscale ht (H.vscale hy (H.vcat a l)),H.vscale ht o⟩

variable {q : Coef α} {Q : Coef ρ} {w : Local α} {W : Local ρ} {s : Shapes α} {S : Shapes ρ}

theorem lastRel (h : CoefRel (rel := rel) q Q) (a : LocalRel (rel := rel) w W)
    (b : ShapesRel (rel := rel) s S) : VecRel rel (lastOf q w s) (lastOf Q W S) :=
  H.vplus (H.vplus (H.vplus (H.vscale a.j H.vunit) (H.vscale (H.mul a.e h.y) b.leaf))
    (H.vscale (H.mul a.h h.c) b.twig)) (H.vscale (H.mul a.b h.d) b.two)

theorem wholeRel (h : CoefRel (rel := rel) q Q) (a : LocalRel (rel := rel) w W)
    (b : ShapesRel (rel := rel) s S) : VecRel rel (wholeOf q w s) (wholeOf Q W S) :=
  H.vplus (H.vcat b.pure (H.vplus (H.vscale a.a H.vunit) (H.vscale (H.mul a.i h.y) b.leaf)))
    (H.vcat b.one (H.vscale a.o H.vunit))

theorem upRel (h : CoefRel (rel := rel) q Q) {t : α} {T : ρ} (ht : rel t T) {e : Vec α}
    {E : Vec ρ} (a : VecRel rel f F) (b : VecRel rel e E) :
    VecRel rel (upOf q t f e) (upOf Q T F E) :=
  H.vplus (H.vscale h.x a) (H.vscale ht b)
end Sound

/-- Depths 0 to 4 and the undepthed row. Nothing else is ever tabulated. -/
def Near : Option ℕ → Prop
  | none => True
  | some d => d < 5

def pairOf : Forest → List Forest
  | .nil => []
  | .node c a => [c,a]

/-- A finite label set closed under first child, tail, prefixes and suffixes. The labels of a menu have this
property (`Bind.needs_labels` in `Growth1324.Lower.Markers.Join.CommonLaw`). Any larger `N` must be checked. -/
structure Needs (N : Finset Forest) : Prop where
  empty : .nil ∈ N
  kids : ∀ u ∈ N, ∀ x ∈ pairOf u, x ∈ N
  parts : ∀ u ∈ N, ∀ x ∈ splits u, x.1 ∈ N ∧ x.2 ∈ N

theorem Needs.child {N : Finset Forest} (n : Needs N) {c a : Forest} (h : .node c a ∈ N) :
    c ∈ N ∧ a ∈ N :=
  ⟨n.kids _ h c List.mem_cons_self,n.kids _ h a (List.mem_cons_of_mem c List.mem_cons_self)⟩

/-- Relate site inputs used by the recursion, restricting label tests to `N`. The marker `s` is not compared directly. -/
structure SiteRel (N : Finset Forest) (z : Site α) (Z : Site ρ) : Prop where
  needs : Needs N
  K : CoefRel (rel := rel) z.K Z.K
  t : rel z.t Z.t
  red : RedRel (rel := rel) z.red Z.red
  shapes : ShapesRel (rel := rel) z.shapes Z.shapes
  fullA : VecRel rel z.fullA Z.fullA
  fullQ : VecRel rel z.fullQ Z.fullQ
  anchor : ∀ k, Near k → ∀ c, ∀ u ∈ N, rel (z.anchor k c u) (Z.anchor k c u)
  lastTest : ∀ c, ∀ u ∈ N, LocalRel (rel := rel) (z.lastTest c u) (Z.lastTest c u)
  gateTest : ∀ d < 5, LocalRel (rel := rel) (z.gateTest d) (Z.gateTest d)
  wholeTest : ∀ k, Near k → ∀ c, ∀ u ∈ N,
    LocalRel (rel := rel) (z.wholeTest k c u) (Z.wholeTest k c u)
  plain : LocalRel (rel := rel) z.plain Z.plain

namespace Sound
include H
variable {N : Finset Forest} {z : Site α} {Z : Site ρ} (h : SiteRel (rel := rel) N z Z)
  (g : safe z.red.div)
include h

section Exact
include g

theorem joinRel {k : Option ℕ} (n : Near k) {u : Forest} (hu : u ∈ N) {w e : Vec α}
    {W E : Vec ρ} (a : VecRel rel w W) (b : VecRel rel e E) :
    TripRel (rel := rel) (joinStep z k u w e) (joinStep Z k u W E) :=
  ⟨H.rerootRel h.K.y h.t (h.anchor k n false u hu) h.red g a,a,H.upRel h.K h.t a b⟩

theorem depthStepRel {d : ℕ} (n : d < 5) {q : Vec α} {Q : Vec ρ} (a : VecRel rel q Q) :
    TripRel (rel := rel) (depthStep z d q) (depthStep Z d Q) :=
  H.joinRel h g (k := some d) n h.needs.empty (H.vscale h.t (H.vcat h.fullA a))
    (H.vplus (H.vcat h.fullA (H.lastRel h.K (h.gateTest d n) h.shapes))
      (H.wholeRel h.K (h.wholeTest (some d) n _ _ h.needs.empty) h.shapes))

theorem depthRel (d : ℕ) (n : d < 5) : TripRel (rel := rel) (depth z d) (depth Z d) := by
  induction d with
  | zero => exact H.depthStepRel h g n h.fullQ
  | succ d ih => exact H.depthStepRel h g n (ih (by omega)).K

/-- Every exact state of the finite set, by recursion on the label. -/
theorem exactRel (u : Forest) (hu : u ∈ N) (k : Option ℕ) (n : Near k) :
    TripRel (rel := rel) (states z u k) (states Z u k) := by
  induction u generalizing k with
  | nil =>
    cases k with
    | none => exact ⟨h.shapes.pure,H.vunit,H.vunit⟩
    | some d => exact H.depthRel h g d n
  | node c a ic ia =>
    obtain ⟨hc,ha⟩ := h.needs.child hu
    have A := (ia ha k n).A
    exact H.joinRel h g n hu (H.vscale h.t (H.vcat A (ic hc none trivial).K))
      (H.vplus (H.vcat A (H.lastRel h.K (h.lastTest _ c hc) h.shapes))
        (H.wholeRel h.K (h.wholeTest k n _ _ hu) h.shapes))
end Exact

theorem feedbackRel (k : Option ℕ) : VecRel rel (feedback z k) (feedback Z k) := by
  cases k with
  | none => exact H.vscale h.t h.shapes.pure
  | some _ => exact H.vzero
end Sound

structure BlockRel (m : Block α) (M : Block ρ) : Prop where
  t : rel m.t M.t
  Q : VecRel rel m.Q M.Q
  R : VecRel rel m.R M.R
  Z : VecRel rel m.Z M.Z

namespace Sound
include H

/-- Division by the three pivots and by the coupled determinant, each with its signed guard. -/
theorem awayRel {q : Coef α} {Q : Coef ρ} (hq : CoefRel (rel := rel) q Q) {m : Block α}
    {M : Block ρ} (hm : BlockRel (rel := rel) m M) {k : Red α} {K : Red ρ}
    (hk : RedRel (rel := rel) k K) (g : m.Safe q safe k) {b : α} {B : ρ} (hb : rel b B)
    {f : Vec α} {F : Vec ρ} (hf : VecRel rel f F) :
    VecRel rel (m.away q k b f) (M.away Q K B F) := by
  have den {r : α} {R : ρ} (a : rel r R) : rel (m.den q r) (M.den Q R) :=
    H.sub (H.sub H.one hm.Q.empty) (H.mul a (H.add hq.x hm.Z.empty))
  have vd : rel (m.valDen q) (M.valDen Q) := H.sub H.one (H.mul hm.R.val hq.x)
  have solve {f : Vec α} {F : Vec ρ} {a : α} {A : ρ} (hf : VecRel rel f F) (ha : rel a A) :
      VecRel rel (m.solve q f a) (M.solve Q F A) := by
    have e : rel (m.e q f) (M.e Q F) := H.div g.outer hf.empty (den hm.R.empty)
    have ke : rel (m.ke q f) (M.ke Q F) := H.mul (H.add hq.x hm.Z.empty) e
    have te := H.mul hm.t e
    have j : rel (m.j q f) (M.j Q F) :=
      H.div g.outer (H.add (H.add (H.add (H.add hf.single (H.mul te hm.Q.empty))
        (H.mul e hm.Q.single)) (H.mul hm.R.empty (H.add (H.mul e hm.Z.single)
          (H.mul te hm.Z.empty)))) (H.mul hm.R.single ke)) (den hm.R.empty)
    have kj : rel (m.kj q f) (M.kj Q F) :=
      H.add (H.add (H.mul hq.x j) (H.mul e hm.Z.single)) (H.mul (H.add j te) hm.Z.empty)
    have me : rel (m.mix Vec.empty) (M.mix Vec.empty) :=
      H.add hm.Q.empty (H.mul hm.R.val hm.Z.empty)
    have v : rel (m.v q f a) (M.v Q F A) :=
      H.div g.value (H.add hf.val (H.mul ha (H.add hm.Q.val (H.mul hm.R.val hm.Z.val)))) vd
    have l : rel (m.l q f a) (M.l Q F A) :=
      H.div g.inner (H.add (H.add (H.add hf.l (H.mul hm.R.l ke)) (H.mul (H.mul hm.t ha) me))
        (H.mul ha (H.add hm.Q.l (H.mul hm.R.val hm.Z.l)))) (den hm.R.val)
    have n := H.add l (H.mul hm.t ha)
    have tr : rel (m.tr q f a) (M.tr Q F A) :=
      H.div g.inner (H.add (H.add (H.add hf.tree (H.mul hm.R.tree ke))
        (H.mul (H.mul (H.mul hm.t hq.y) n) me))
        (H.mul ha (H.add hm.Q.tree (H.mul hm.R.val hm.Z.tree)))) (den hm.R.val)
    have two : rel (m.two q f a) (M.two Q F A) :=
      H.div g.inner (H.add (H.add (H.add (H.add (H.add hf.ll (H.mul hm.R.ll ke))
        (H.mul hm.R.l kj)) (H.mul (H.mul hm.t n) me))
        (H.mul n (H.add hm.Q.single (H.mul hm.R.val hm.Z.single))))
        (H.mul ha (H.add hm.Q.ll (H.mul hm.R.val hm.Z.ll)))) (den hm.R.val)
    exact ⟨e,j,v,l,tr,two⟩
  have det : rel (m.divisor q k) (M.divisor Q K) :=
    H.sub hk.div (H.jRel hk (solve H.vzero H.one))
  exact solve hf (H.div g.det (H.sub (H.jRel hk (solve hf H.zero)) (H.mul hk.cs hb)) det)

variable {N : Finset Forest} {z : Site α} {Z : Site ρ} (h : SiteRel (rel := rel) N z Z)
  (g : safe z.red.div) (hU : (blockOf z none).Safe z.K safe z.red)
  (hV : ∀ d < 5, (blockOf z (some d)).Safe z.K safe z.red)

include h in
theorem blockRel (k : Option ℕ) : BlockRel (rel := rel) (blockOf z k) (blockOf Z k) :=
  ⟨h.t,H.vscale h.t h.fullQ,H.feedbackRel h k,
    H.vscale h.t (H.lastRel h.K h.plain h.shapes)⟩

include h g in
theorem coreRel {k : Option ℕ} (s : (blockOf z k).Safe z.K safe z.red) {b : α} {B : ρ}
    (hb : rel b B) {p v : Vec α} {P V : Vec ρ} (hp : VecRel rel p P) (hv : VecRel rel v V) :
    VecRel rel (core z k b p v) (core Z k B P V) := by
  have W := H.awayRel h.K (H.blockRel h k) h.red s hb hp
  exact H.upRel h.K h.t W (H.vplus (H.vcat (H.rerootRel h.K.y h.t hb h.red g W)
    (H.lastRel h.K h.plain h.shapes)) hv)

omit H in
theorem others_mem {k : Option ℕ} {u : Forest} {q : Forest × Forest} (hq : q ∈ others k u) :
    q ∈ splits u := by
  cases k with
  | none => exact List.mem_of_mem_erase hq
  | some _ => exact hq

include h g in
theorem knownRel {k : Option ℕ} (n : Near k) {a c : Forest} (hu : .node c a ∈ N) :
    VecRel rel (known z k a c) (known Z k a c) := by
  obtain ⟨hc,ha⟩ := h.needs.child hu
  refine H.vplus (H.vplus (H.vcat (H.exactRel h g a ha k n).A
    (H.lastRel h.K (h.lastTest _ c hc) h.shapes)) (H.vsum _ fun q hq ↦ ?_))
    (H.wholeRel h.K (h.wholeTest k n _ _ hu) h.shapes)
  obtain ⟨l,r⟩ := h.needs.parts _ hu q hq
  exact H.vcat (H.exactRel h g q.2 r k n).A (H.lastRel h.K (h.lastTest _ q.1 l) h.shapes)

include h g in
theorem sourceRel {k : Option ℕ} (n : Near k) {a c : Forest} (hu : .node c a ∈ N)
    {p : Forest → Vec α} {P : Forest → Vec ρ} (hp : ∀ u ∈ N, VecRel rel (p u) (P u)) :
    VecRel rel (source z k a c p) (source Z k a c P) := by
  refine H.vplus (H.vplus (H.exactRel h g _ hu k n).W (H.vscale h.t (H.vsum _ fun q hq ↦ ?_)))
    (H.vcat (H.feedbackRel h k) (H.vscale h.t (H.knownRel h g n hu)))
  obtain ⟨l,r⟩ := h.needs.parts _ hu q (others_mem hq)
  exact H.vcat (H.exactRel h g q.2 r k n).A (hp q.1 l)

include h g hU in
theorem promRel (n : ℕ) (u : Forest) (hu : u ∈ N) :
    VecRel rel (promU z n u) (promU Z n u) := by
  induction n generalizing u with
  | zero => exact H.vzero
  | succ n ih =>
    cases u with
    | nil => exact H.vzero
    | node c a =>
      exact H.coreRel h g hU (h.anchor none trivial true _ hu)
        (H.sourceRel h g (k := none) trivial hu ih) (H.knownRel h g (k := none) trivial hu)

include h g hU hV in
theorem rowRel {b : α} {B : ρ} (hb : rel b B) {d : ℕ} (n : d < 5) (u : Forest) (hu : u ∈ N) :
    VecRel rel (rowAt z b d u) (rowAt Z B d u) := by
  cases u with
  | nil => exact H.vzero
  | node c a =>
    exact H.coreRel h g (hV d n) hb
      (H.sourceRel h g (k := some d) n hu (H.promRel h g hU _))
      (H.knownRel h g (k := some d) n hu)

include h g hV in
theorem gammaRel : VecRel rel (gammaOf z) (gammaOf Z) :=
  H.coreRel h g (hV 0 (by decide)) H.one H.vzero H.vzero
end Sound
end Proofs
end Domino.Motif.Eight.Arith
