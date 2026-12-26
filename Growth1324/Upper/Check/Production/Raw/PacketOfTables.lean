import Growth1324.Upper.Check.Production.Raw.RawTransfer

/-! A packet for given raw tables. Every pin holds by lookup, so `Pins` is not empty.

The witness has one premise beyond the tables, `EqualLanes`. The rows written here store one
close value for all lanes, so the 8 header rows must have the same close value in every lane.
`Pins` and `evidence_of_raw` do not have this premise. -/

namespace RawJoin
open Assembly Sharded PayTab Graph.Binding
open Folded.Order.Arithmetic

/-- A word of stride 0. Each lane reads `v`. -/
def flat (t : ℕ) (v : ℤ) : RowSource.Word t :=
  ⟨0,0,Vector.ofFn fun i => i.elim0,fun _ => (0,.down),-v,0,0,0,0⟩

theorem flat_value (t u a : ℕ) (v : ℤ) :
    result (SliceGuard.select (RowSource.view (flat t v)) a) u = v := by
  unfold result Packed.valueAt
  rw [show (SliceGuard.select (RowSource.view (flat t v)) a).stride = 0 from rfl,
    show (SliceGuard.select (RowSource.view (flat t v)) a).bias = -v from rfl,
    Nat.pow_zero,Nat.mod_one,Int.natCast_zero]
  omega

def flatRow (m t : ℕ) (near up : ℤ) : RowSource.Row m t :=
  ⟨flat 60 near,flat 60 0,flat 30 0,flat 0 0,Vector.replicate m ⟨0,0,0,0⟩,flat t up,flat 30 0,
    0,0,⟨[],fun _ => 0,0,0,0⟩⟩

variable (T : Bank) (n : Bool → Fin 8 → ℤ)

/-- The extra premise of the witness: at each header row all lanes have the close value `n`. -/
def EqualLanes : Prop := ∀ t l r, (T.head t).near l r = n t r

def Bank.rest (t : Bool) : Rest (T.core t) where
  pack := (T.head t).plan
  a := (T.head t).scale
  X := fun _ _ => 0
  word := fun _ => 0
  w := (T.head t).room
  table := Vector.ofFn fun i =>
    let r := ((BoundaryParts.rankRow 16796).symm i).1
    flatRow (T.core t).m (T.core t).t (n t r) ((T.head t).up r)
  basis := T.basis t

def Bank.layout (t : Bool) : Gauge.Layout ((T.core t).fill (T.rest n t)) :=
  let w := T.side t
  ⟨w.r,w.g,w.a,w.h,w.inv,
    ⟨w.constants.t,w.constants.wc,w.constants.cap,w.constants.C,w.constants.u,w.constants.b,
      w.constants.H⟩,⟨w.words.t,w.words.wc,w.words.C⟩,w.mode⟩

/-- The packet of one common set of tables. The block inputs `values` are zero. No pin reads
them. -/
def Bank.packet : Gauge.Packet where
  q := T.q
  gauge := T.gauge
  features := fun i => T.features (SiteIndex.rank i).val
  tree := T.tree
  h := T.h
  out := T.out
  label := T.label
  tags := T.tags
  freeGauge := T.freeGauge
  free := T.free
  d := T.graph
  p := T.plan
  strict := false
  u := T.copy
  sheets := fun t => (T.core t).fill (T.rest n t)
  layout := T.layout n
  values := fun _ => ⟨fun _ => 0,0,fun _ => 0,false,fun _ => 0⟩
  policy := T.policy
  move := T.move

theorem fetch_rest (t : Bool) (r : Fin 8) (i : Fin 16796) :
    RowSource.fetch (Gauge.deck ((T.core t).fill (T.rest n t))) (r,i) =
      flatRow (T.core t).m (T.core t).t (n t r) ((T.head t).up r) := by
  change (Vector.ofFn _).get (BoundaryParts.rankRow 16796 (r,i)) = _
  exact (get_vec _ _).trans (congrArg (fun z : Signed.Reserve 16796 =>
    flatRow (T.core t).m (T.core t).t (n t z.1) ((T.head t).up z.1))
    ((BoundaryParts.rankRow 16796).symm_apply_apply (r,i)))

/-- What the payment of a code reads: block entries, output rows, price, gauge, tags, free map
and labels. For the packet of the tables each is a lookup, at every word and with no premise. -/
theorem lookups (w : Graph.Word) :
    let x := (Gauge.input (T.packet n)).data
    (∀ i, x.d.blocks i = T.graph.blocks i) ∧ (∀ c s, x.out c s = T.out c s) ∧ x.h w = T.h w ∧
      x.freeGauge w = T.freeGauge w ∧ x.tags w = T.tags w ∧ x.free = T.free ∧
      ∀ l, x.label l = T.label l :=
  ⟨fun _ => rfl,fun _ _ => rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩

/-- The witness, under the named premise on the 8 header rows. -/
theorem witness (lanes : EqualLanes T n) : Pins (T.packet n) T where
  core t := ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl,fun _ => lane_id _,fun _ _ => rfl,
    fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl⟩
  basis t := ⟨rfl,rfl,rfl,rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,
    fun _ _ _ => rfl⟩
  head t := ⟨rfl,rfl,rfl,fun _ _ => rfl,rfl,rfl,rfl,rfl,fun _ => rfl,rfl,
    fun l r => by
      dsimp only
      erw [fetch_rest T n t r rim]
      exact (flat_value ..).trans (lanes t l r).symm,
    fun r => by
      erw [fetch_rest T n t r rim]
      exact flat_value ..⟩
  side t := ⟨rfl,rfl,rfl,rfl,fun i => congrFun Option.map_id _,rfl,rfl,
    fun j => congrArg (T.side t).constants.cap (key_id j).symm,
    fun i j => congrArg ((T.side t).constants.C i) (key_id j).symm,rfl,rfl,fun _ => rfl,rfl,rfl,
    fun i j => congrArg ((T.side t).words.C i) (wide_id j).symm,rfl⟩
  width _ := rfl
  offset _ := rfl
  features i := by
    change T.features (SiteIndex.rank (SiteIndex.unrank i)).val = _
    rw [SiteIndex.rankUnrank]
  q _ _ := rfl
  gauge _ _ := rfl
  h _ := rfl
  tree := rfl
  graph := ⟨⟨fun _ _ => rfl,fun _ _ => rfl⟩,KeyPack.linked_plan _ _,fun _ _ => rfl⟩
  strict := rfl
  move := ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl,fun _ => rfl,rfl,fun _ => rfl,fun _ => rfl,rfl,rfl,
    fun _ => rfl,fun _ _ => rfl⟩
  out _ _ _ _ := rfl
  dest _ _ _ := ⟨rfl,rfl⟩
  label _ _ := ⟨fun _ => rfl,rfl,rfl⟩

/-! ### A small bank -/

/-- One active column, `r` scalar lanes and 8 column lanes. The entries of `A` differ. -/
def smallCore (r : ℕ) : Core where
  k := 1
  r := r
  m := r + 8*1
  l := 1
  t := 0
  z := 0
  pick := ⟨fun _ => 0,fun _ _ _ => Subsingleton.elim _ _⟩
  idx := finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv.symm)
  A := fun i j => 8*i.1.val + j.1.val
  H := fun i j => i.val + j.1.val
  Z := fun _ _ => 0
  dual := fun j => j.1.val + 1
  c := fun i j => i.val + 8*j.val

/-- `r` gives the ranks, `f` the features, `row` the row words and `lab` the label flags. -/
def small (r : Bool → ℕ) (f : ℕ → List ℕ) (row : ℕ → ℕ) (lab : ℕ → Bool) : Bank where
  core t := smallCore (r t)
  head _ := ⟨1,1,0,fun j => if j = 0 then .up else .nearest,0,0,0,0,fun j => j.1.val,1,
    fun _ i => i.val,fun i => 8+i.val⟩
  side _ := ⟨1,2,3,4,fun i => if i = 0 then some (0 : Fin 1) else none,
    ⟨1,2,fun _ => 3,fun i _ => i.val,4,5,fun j => j.1.val⟩,⟨6,7,fun i _ => i.val⟩,true⟩
  basis _ := ⟨1,41,0,0,fun i _ j => i.val+j.val,fun i _ j => i.val+2*j.val,
    fun i _ j => i.val+j.val,fun i _ j => i.val+2*j.val⟩
  mats _ := ⟨.leaf 0,.leaf (0,0)⟩
  tiers t := record t (r t) 4 1 1 ⟨20,0⟩
  policy _ := ⟨20,0⟩
  features := f
  rows := Tab.fill f 15 0
  walks := .leaf ⟨0,Vector.replicate 11 (0,0)⟩
  q _ := 0
  gauge _ := 1
  h w := w.length + 1
  tags w := [w.length + 1]
  freeGauge w := w.length + 2
  free := ⟨fun i _ => i.val,fun _ => 1,fun i _ => i.val,fun i j => i.val+2*j.val,fun _ => 1,1⟩
  tree := ⟨Folded.Order.ao,⟨0,1,1,1,none,none,none,[]⟩,.nil⟩
  dir := ⟨1,fun _ => 0,fun _ => Folded.Order.ao⟩
  joint := ⟨fun _ => 0,fun _ => 0,row⟩
  lab := lab
  out c i _ := c + i
  label l _ := l
  copy := ⟨fun c i => some fun _ => c + i,fun l => some fun _ => l⟩
  move := ⟨1,⟨0,40,0,1,fun _ _ => 1,fun j => if j = 0 then 1 else 0,1,
    ⟨fun _ => 0,fun _ _ _ => Subsingleton.elim _ _⟩,fun _ => 2,1,1,fun _ => 1⟩,fun i _ => i.val,
    fun c i => c + i,fun l => l⟩
  columns := ⟨0,0,fun _ => ⟨0,0⟩,fun _ => ⟨0,0⟩,fun _ => ⟨0,0⟩⟩
  cc := 1
  cap := 1
  ns := []

def smallNear (_ : Bool) (i : Fin 8) : ℤ := i.val

theorem small_lanes (r : Bool → ℕ) (f : ℕ → List ℕ) (row : ℕ → ℕ) (lab : ℕ → Bool) :
    EqualLanes (small r f row lab) smallNear := fun _ _ _ => rfl

/-- All pins hold for the packet of any small bank. The lane premise is discharged. -/
theorem small_pins (r : Bool → ℕ) (f : ℕ → List ℕ) (row : ℕ → ℕ) (lab : ℕ → Bool) :
    Pins ((small r f row lab).packet smallNear) (small r f row lab) :=
  witness _ _ (small_lanes r f row lab)

end RawJoin
