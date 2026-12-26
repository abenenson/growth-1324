module

public import Growth1324.Lower.Analytic.Slope.Rows.PackedSeries

/-! # Anchors and row cells of one label over packed series

EVALUATOR ONLY. No theorem here links it to the actual anchors.

The four sites are the red root, the zero of the undepthed divisor, the zero of the depthed divisor and the axis line
at the marker. A label is a list of roots. Undepthed data are needed for every segment of that list, depthed data for
its suffixes, and promoted parents for its prefixes. The evaluator passes these parents to each depth. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det Forest
noncomputable section

/-- One promoted block after elimination. `top` supplies the dot product and `inv` the inverse factor for the value. The `a` and `v` entries map the source and
value to the parent. Entries that are always zero are left out. -/
structure Blk where
  top : V6
  a00 : Pk
  a10 : Pk
  a11 : Pk
  a22 : Pk
  a30 : Pk
  a33 : Pk
  a40 : Pk
  a43 : Pk
  a44 : Pk
  a50 : Pk
  a51 : Pk
  a53 : Pk
  a55 : Pk
  v2 : Pk
  v3 : Pk
  v4 : Pk
  v5 : Pk
  inv : Pk

/-- Data of one site that do not depend on a label. `ics` has length one. Vectors named `t…` carry the size as a
factor. `last` and `whole` list the tests with a nonzero price. -/
structure Kit where
  p : Par
  x : Pk
  t : Pk
  ty : Pk
  dl : Pk
  dt : Pk
  dll : Pk
  cs : Pk
  ics : Pk
  idiv : Pk
  unit : V6
  tpure : V6
  last : List (Four × V6)
  whole : List (Four × V6)
  none : Blk
  some : Blk

/-- One vector at each site. -/
structure Quad where
  r : V6
  f : V6
  d : V6
  l : V6

structure Use where
  r : Bool
  f : Bool
  d : Bool
  l : Bool

structure Env where
  one : Par
  r : Kit
  f : Kit
  d : Kit
  l : Kit
  /-- `t * A` of the empty label at depths 0 to 4. -/
  nils : List Quad

def on (m : Use) (E : Env) (g : Kit → (Quad → V6) → V6) : Quad :=
  ⟨cond m.r (g E.r Quad.r) zeroV,cond m.f (g E.f Quad.f) zeroV,cond m.d (g E.d Quad.d) zeroV,
    cond m.l (g E.l Quad.l) zeroV⟩

def strictQ (q : Quad) : Quad :=
  match strictV q.r, strictV q.f, strictV q.d, strictV q.l with
  | ⟨a,b,c,d,e,f⟩, ⟨a',b',c',d',e',f'⟩, ⟨g,h,i,j,k,l⟩, ⟨g',h',i',j',k',l'⟩ =>
    ⟨⟨a,b,c,d,e,f⟩,⟨a',b',c',d',e',f'⟩,⟨g,h,i,j,k,l⟩,⟨g',h',i',j',k',l'⟩⟩

def sameFour (a b : Four) : Bool :=
  Nat.beq a.none b.none && (Nat.beq a.one b.one && (Nat.beq a.path b.path && Nat.beq a.pair b.pair))

def look (f : Four) : List (Four × V6) → Option V6
  | [] => none
  | a :: l => cond (sameFour f a.1) (some a.2) (look f l)

/-- The same test at all sites. -/
def tests (E : Env) (get : Kit → List (Four × V6)) (f : Four) : Option Quad :=
  match look f (get E.r), look f (get E.f), look f (get E.d), look f (get E.l) with
  | some a, some b, some c, some d => some ⟨a,b,c,d⟩
  | _, _, _, _ => none

namespace Kit
variable (z : Kit)

def J (W : V6) : Pk :=
  ((W.val.add z.p (z.dl.mul z.p W.l)).add z.p (z.dt.mul z.p W.tree)).add z.p (z.dll.mul z.p W.ll)

def rest (h b : Pk) : Pk := h.sub z.p (z.cs.mul z.p (b.lift z.p))

/-- `t * A` from the state vector and its value coordinate. -/
def fill (W : V6) (v : Pk) : V6 :=
  let p := z.p
  let e := z.t.mul p W.empty
  let u := z.t.mul p v
  let l := z.t.mul p (W.l.add p u)
  tightV p ⟨e,z.t.mul p (W.single.add p e),u,l,(z.t.mul p W.tree).add p (z.ty.mul p l),
    (z.t.mul p W.ll).add p (z.t.mul p l)⟩

def dot (c V : V6) : Pk :=
  let p := z.p
  ((((c.empty.mul p V.empty).add p (c.single.mul p V.single)).add p (c.val.mul p V.val)).add p
    ((c.l.mul p V.l).add p (c.tree.mul p V.tree))).add p (c.ll.mul p V.ll)

/-- The promoted parent from its source and value, before `t * known`. -/
def parent (k : Blk) (V : V6) (x : Pk) : V6 :=
  let p := z.p
  ⟨k.a00.mul p V.empty,
    (k.a10.mul p V.empty).add p (k.a11.mul p V.single),
    (k.a22.mul p V.val).add p (k.v2.mul p x),
    ((k.a30.mul p V.empty).add p (k.a33.mul p V.l)).add p (k.v3.mul p x),
    (((k.a40.mul p V.empty).add p (k.a43.mul p V.l)).add p (k.a44.mul p V.tree)).add p (k.v4.mul p x),
    ((((k.a50.mul p V.empty).add p (k.a51.mul p V.single)).add p (k.a53.mul p V.l)).add p
      (k.a55.mul p V.ll)).add p (k.v5.mul p x)⟩
end Kit

def markOf (one : Par) (z : Kit) (h : Pk) : Pk := ((h.head).mul one z.ics).strict

/-- The value coordinate where the divisor has a simple zero, and where it is not zero. -/
def valueAtZero (z : Kit) (inv h b : Pk) : Pk := (((((z.rest h b).shift z.p).tight z.p).mul z.p inv).tight z.p).strict
def valueAt (z : Kit) (inv h b : Pk) : Pk := ((((z.rest h b).tight z.p).mul z.p inv).tight z.p).strict

/-- One exact label: its anchor, and at each site the state and `t * A`. -/
structure Step where
  b : Pk
  W : Quad
  T : Quad

/-- `C` is the parent vector of the first child list and `A` is `t * A` of the tail. The anchor comes from the red
root, or from `anch` when that site is not in use. -/
def step (E : Env) (m : Use) (anch : Pk) (C A : Quad) : Step :=
  match strictQ (on m E fun z g ↦ catV z.p (g A) (g C)) with
  | ⟨a,b,c,d⟩ =>
    match (cond m.r (markOf E.one E.r (E.r.J a)) anch).strict with
    | ⟨x,r,g,o⟩ =>
      match strictQ ⟨cond m.r (E.r.fill a (valueAtZero E.r E.r.idiv (E.r.J a) ⟨x,r,g,o⟩)) zeroV,
          cond m.f (E.f.fill b (valueAt E.f E.f.idiv (E.f.J b) ⟨x,r,g,o⟩)) zeroV,
          cond m.d (E.d.fill c (valueAt E.d E.d.idiv (E.d.J c) ⟨x,r,g,o⟩)) zeroV,
          cond m.l (E.l.fill d (valueAt E.l E.l.idiv (E.l.J d) ⟨x,r,g,o⟩)) zeroV⟩ with
      | ⟨a',b',c',d'⟩ => ⟨⟨x,r,g,o⟩,⟨a,b,c,d⟩,⟨a',b',c',d'⟩⟩

def more (z : Kit) (V T : V6) : Option V6 → V6
  | none => V
  | some L => plusV z.p V (catV z.p T L)
def also (z : Kit) (V : V6) : Option V6 → V6
  | none => V
  | some L => plusV z.p V L

def part (g : Quad → V6) : Option Quad → Option V6
  | none => none
  | some q => some (g q)

/-- The parent vector of an exact label. -/
def parentQ (E : Env) (m : Use) (W A : Quad) (last whole : Option Quad) : Quad :=
  strictQ (on m E fun z g ↦
    tightV z.p (also z (more z (scaleV z.p z.x (g W)) (g A) (part g last)) (part g whole)))

structure Kid where
  K : Quad
  T : Quad

/-- Undepthed data of an inner label. The parent vector is evaluated only where it is used. -/
def kid (E : Env) (m : Use) : Forest → Kid
  | .nil => ⟨⟨E.r.unit,E.f.unit,E.d.unit,E.l.unit⟩,⟨E.r.tpure,E.f.tpure,E.d.tpure,E.l.tpure⟩⟩
  | .node c a =>
    match kid E m a with
    | ⟨_,A⟩ =>
      match kid E m c with
      | ⟨C,_⟩ =>
        match step E m .nil C A with
        | ⟨_,W,T⟩ => ⟨parentQ E m W A (tests E Kit.last (uFour false c))
            (tests E Kit.whole (uFour false (.node c a))),T⟩

/-- One root of a label with the parent vector of its child list. -/
structure Root1 where
  c : Forest
  C : Quad

def rootsOf (E : Env) (m : Use) : Forest → List Root1
  | .nil => []
  | .node c a =>
    match (kid E m c).K with
    | ⟨x,y,z,w⟩ => ⟨c,⟨x,y,z,w⟩⟩ :: rootsOf E m a

def forestOf : List Root1 → Forest
  | [] => .nil
  | a :: l => .node a.c (forestOf l)

/-- All nonempty suffixes, longest first. The second list supplies fallback anchors, defaulting to `.nil` if absent. -/
def runs (E : Env) (m : Use) (nilT : Quad) : List Root1 → List Pk → List Step
  | [], _ => []
  | a :: l, bs =>
    match runs E m nilT l bs.tail with
    | [] => [step E m (bs.headD .nil) a.C nilT]
    | s :: r => step E m (bs.headD .nil) a.C s.T :: s :: r

def tailT (nilT : Quad) : List Step → List Quad
  | [] => []
  | _ :: l => l.map Step.T ++ [nilT]

def foldCat (E : Env) (m : Use) : Quad → List Quad → List Quad → Quad
  | V, T :: Ts, P :: Ps =>
    match strictQ (on m E fun z g ↦ plusV z.p (g V) (catV z.p (g T) (g P))) with
    | ⟨a,b,c,d⟩ => foldCat E m ⟨a,b,c,d⟩ Ts Ps
  | V, _, _ => V

/-- `t * known`. `none` stands for zero. `Ts` lists `t * A` of the proper suffixes, the empty one last. -/
def knownQ (E : Env) (m : Use) (first : Option Quad) (Ts : List Quad) (pre : List (Option Quad))
    (whole : Option Quad) : Option Quad :=
  let join (q L : Quad) (o : Option Quad) : Option Quad :=
    some (strictQ (on m E fun z g ↦ also z (catV z.p (g q) (g L)) (part g o)))
  let rec go : List Quad → List (Option Quad) → Option Quad
    | T :: Ts, some L :: ps => join T L (go Ts ps)
    | _ :: Ts, none :: ps => go Ts ps
    | _, _ => whole
  match Ts, first with
  | T :: _, some L => join T L (go Ts pre)
  | _, _ => go Ts pre

/-- The anchor and parent vector of a promoted prefix. -/
structure Prom where
  b : Pk
  P : Quad

def withKnown (E : Env) (m : Use) (V : Quad) (kn : Option Quad) : Quad :=
  match kn with
  | none => strictQ (on m E fun z g ↦ tightV z.p (g V))
  | some q => strictQ (on m E fun z g ↦ tightV z.p (plusV z.p (g V) (catV z.p z.tpure (g q))))

/-- The undepthed promoted row of a prefix. `S` are its suffix steps and `Ps` the shorter promoted rows. -/
def promote (E : Env) (m : Use) (anch : Pk) (nilT : Quad) (l : List Root1) (pre : List (Option Quad))
    (S : List Step) (Ps : List Quad) : Prom :=
  match S with
  | [] => ⟨.nil,⟨zeroV,zeroV,zeroV,zeroV⟩⟩
  | s :: r =>
    let Ts := r.map Step.T ++ [nilT]
    let kn := knownQ E m (match l with | [] => none | a :: _ => tests E Kit.last (uFour false a.c)) Ts pre
      (tests E Kit.whole (uFour true (forestOf l)))
    match withKnown E m (foldCat E m s.W Ts Ps) kn with
    | ⟨_,f,d,l'⟩ =>
      match (cond m.f (markOf E.one E.f (E.f.dot E.f.none.top f)) anch).strict with
      | ⟨x,r,g,o⟩ =>
        ⟨⟨x,r,g,o⟩,strictQ ⟨zeroV,
          cond m.f (tightV E.f.p (also E.f (E.f.parent E.f.none f
            (valueAtZero E.f E.f.none.inv (E.f.dot E.f.none.top f) ⟨x,r,g,o⟩)) (part Quad.f kn))) zeroV,
          cond m.d (tightV E.d.p (also E.d (E.d.parent E.d.none d
            (valueAt E.d E.d.none.inv (E.d.dot E.d.none.top d) ⟨x,r,g,o⟩)) (part Quad.d kn))) zeroV,
          cond m.l (tightV E.l.p (also E.l (E.l.parent E.l.none l'
            (valueAt E.l E.l.none.inv (E.l.dot E.l.none.top l') ⟨x,r,g,o⟩)) (part Quad.l kn))) zeroV⟩⟩

/-- Anchors that a stage may receive instead of computing them. -/
structure Table where
  /-- undepthed segments, by end and then by start -/
  segs : List (List Pk)
  /-- depthed suffixes, by depth and then by start -/
  tails : List (List Pk)
  /-- undepthed promoted prefixes, by length -/
  marks : List Pk

/-- All prefixes, from the shortest. Returns the steps of the whole label, the promoted parents and the anchors. -/
def prefixes (E : Env) (m m' : Use) (nilT : Quad) (L : List Root1) (pre : List (Option Quad)) :
    ℕ → ℕ → List (List Pk) → List Pk → List Quad → List (List Pk) → List Pk → List Step →
      List Step × List Quad × List (List Pk) × List Pk
  | 0, _, _, _, Ps, sg, mk, S => (S,Ps,sg,mk)
  | k+1, j, gs, gm, Ps, sg, mk, _ =>
    match runs E m nilT (L.take j) (gs.headD []) with
    | [] => ([],Ps,sg,mk)
    | s :: r =>
      match promote E m' (gm.headD .nil) nilT (L.take j) pre (s :: r) Ps with
      | ⟨⟨x,y,z,w⟩,⟨a,b,c,d⟩⟩ =>
        prefixes E m m' nilT L pre k (j+1) gs.tail gm.tail (Ps ++ [⟨a,b,c,d⟩]) (sg ++ [(s :: r).map Step.b])
          (mk ++ [⟨x,y,z,w⟩]) (s :: r)

def preTests (E : Env) (L : List Root1) : List (Option Quad) :=
  (List.range L.length).map fun i ↦ tests E Kit.last (uFour true (forestOf (L.take (i+1))))

/-- The anchor table and depth outputs. For `label` with five entries in `E.nils`, `Out.nums` reads twelve anchors and ten row vectors. -/
structure Out where
  table : Table
  deep : List Pk
  stop : List V6
  prom : List V6

/-- One depth: anchors of the suffixes, the promoted anchor and both rows. -/
def atDepth (E : Env) (m m' : Use) (L : List Root1) (pre : List (Option Quad)) (Ps : List Quad) (d : ℕ)
    (nilT : Quad) (anch : List Pk) : List Pk × Pk × V6 × V6 :=
  let S := runs E m nilT L anch
  match S with
  | [] => ([],.nil,zeroV,zeroV)
  | s :: r =>
    let Ts := r.map Step.T ++ [nilT]
    let u := forestOf L
    let first := match L with | [] => none | a :: _ => tests E Kit.last (uFour false a.c)
    let kn := knownQ E m' first Ts pre (tests E Kit.whole (labelFour (some d) true u))
    let V := strictQ (on m' E fun z g ↦ tightV z.p (g (foldCat E m' s.W Ts Ps)))
    let mark := (cond m'.d (((E.d.dot E.d.some.top V.d).head).mul E.one E.d.ics) .nil).strict
    ((s :: r).map Step.b,mark,
      cond m.l (strictV (also E.l (more E.l (scaleV E.l.p E.l.x s.W.l) (Ts.headD nilT).l (part Quad.l first))
        (part Quad.l (tests E Kit.whole (labelFour (some d) false u))))) zeroV,
      cond m'.l (strictV (also E.l (E.l.parent E.l.some V.l
        (valueAt E.l E.l.some.inv (E.l.dot E.l.some.top V.l) mark)) (part Quad.l kn))) zeroV)

def zipDepth (E : Env) (m m' : Use) (L : List Root1) (pre : List (Option Quad)) (Ps : List Quad) :
    ℕ → List Quad → List (List Pk) → List (List Pk × Pk × V6 × V6)
  | _, [], _ => []
  | d, q :: l, gs => atDepth E m m' L pre Ps d q (gs.headD []) :: zipDepth E m m' L pre Ps (d+1) l gs.tail

/-- `mn` and `md` select sites for undepthed and depthed exact states. `mp` and `mq` do so for promoted rows.
The caller controls the `f` flags at depth through `md` and `mq`. -/
def label (E : Env) (mn md mp mq : Use) (anch : Table) (u : Forest) : Out :=
  let nilT := (kid E mn .nil).T
  match rootsOf E ⟨true,mn.f,mn.d,mn.l⟩ u with
  | L =>
    let pre := preTests E L
    match prefixes E mn mp nilT L pre L.length 1 anch.segs anch.marks [] [] [] [] with
    | ⟨_,Ps,sg,mk⟩ =>
      let D := zipDepth E md mq L pre Ps 0 E.nils anch.tails
      ⟨⟨sg,D.map (·.1),mk⟩,D.map (·.2.1),D.map (·.2.2.1),D.map (·.2.2.2)⟩

/-! ## One number for the whole output, so that one evaluation gives every entry -/

def packL (w : ℕ) : List ℕ → ℕ → ℕ
  | [], a => a
  | x :: l, a => nf (Nat.add (Nat.mul a (2^w)) x) fun a ↦ packL w l a

def numsOf (a : Pk) : List ℕ := [a.x,a.r,a.g,a.b]
def numsV (v : V6) : List ℕ :=
  numsOf v.empty ++ numsOf v.single ++ numsOf v.val ++ numsOf v.l ++ numsOf v.tree ++ numsOf v.ll

def Table.nums (t : Table) : List ℕ :=
  (t.segs.flatMap fun l ↦ l.flatMap numsOf) ++ (t.tails.flatMap fun l ↦ l.flatMap numsOf) ++ t.marks.flatMap numsOf
/-- The undepthed anchor, one anchor per entry of `tails` (five for a five-depth table), and the undepthed promoted anchor. -/
def Table.seven (t : Table) : List Pk :=
  ((t.segs.getLastD []).headD .nil) :: (t.tails.map fun l ↦ l.headD .nil) ++ [t.marks.getLastD .nil]

def Out.nums (o : Out) : List ℕ :=
  (o.table.seven ++ o.deep).flatMap numsOf ++ (o.stop ++ o.prom).flatMap numsV

end
end Domino.Motif.Eight.Arith.Pack
