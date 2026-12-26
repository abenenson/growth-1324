import Growth1324.Upper.Check.Production.Raw.RawTables
import Growth1324.Upper.Check.Receipts.SourceData
import Growth1324.Upper.Check.Keys.PackedPacket

/-! The packet source of a bank.

`source B` is an `Intake.Source` for every bank `B`. The row side has no table here. It is the
argument `R` of `sourceWith`, and every theorem below holds for every `R`, so each one survives
when the row decoder supplies it. `source` itself uses the blank side.

`sourceOf` also takes the shapes. That is only needed to state what a wrong shape does. -/
namespace Base
open Intake Assembly Graph.Binding Graph.Binding.KeyPack

/-! ### Shapes -/

/-- Rank 14 at 20 columns and rank 12 at 10. All three lists are identity lists. -/
def shape (t : Bool) : Shape :=
  bif t then ⟨10,12,92,48,List.range 10,List.range 92,List.range 92⟩
  else ⟨20,14,174,48,List.range 20,List.range 174,List.range 174⟩

theorem shape_valid : ∀ t, (shape t).valid = true := by decide +kernel

theorem shape_ranks : (shape false).r = 14 ∧ (shape true).r = 12 := ⟨rfl,rfl⟩

/-- The physical number of a lane is its flat number, as `Bank.sheet` assumes for `X`. -/
theorem lane_order : ∀ t (l : Fin ((shape t).r+8*(shape t).k)), (shape t).atBack l = l.val := by
  decide +kernel

/-- `indexOK` accepts any consistent rank. This is the separate pin. -/
def pinned (x : Source) : Bool :=
  shapeOK (shape false) (x.shapes false) && shapeOK (shape true) (x.shapes true)

theorem pinned_iff (x : Source) : pinned x = true ↔ ∀ t, x.shapes t = shape t := by
  rw [pinned,Bool.and_eq_true,shapeExact,shapeExact]
  constructor
  · rintro ⟨a,b⟩ (_|_)
    · exact a.1.symm
    · exact b.1.symm
  exact fun h => ⟨⟨(h false).symm,(h false) ▸ shape_valid false⟩,
    ⟨(h true).symm,(h true) ▸ shape_valid true⟩⟩

theorem pinned_ranks (x : Source) (h : pinned x = true) :
    (x.shapes false).r = 14 ∧ (x.shapes true).r = 12 := by
  rw [(pinned_iff x).mp h false,(pinned_iff x).mp h true]
  exact shape_ranks

/-! ### The row side, left open -/

/-- What the row decoder supplies. A row value is given for both tiers and the plan picks. -/
structure RowSide (S : Bool → Shape) where
  out : ℕ → ℕ → FreeRound.Vec
  label : ℕ → FreeRound.Vec
  copies : CopiesInt
  values : Fin 392348 → (t : Bool) → RowData (S t)
  dest : ℕ → ℕ → ℤ
  tag : ℕ → ℤ

/-- Zero vectors, no copies and no codes. A placeholder, not data. -/
def blank (S : Bool → Shape) : RowSide S :=
  ⟨fun _ _ _ => 0,fun _ _ => 0,⟨fun _ _ => none,fun _ => none⟩,
    fun _ t => ⟨fun _ => 0,0,fun _ => 0,t,fun _ => 0⟩,fun _ _ => 0,fun _ => 0⟩

/-! ### The source -/

def sourceOf (S : Bool → Shape) (B : Bank) (R : RowSide S) : Source where
  n := 16796
  shapes := S
  data := fun t => B.sheet (S t) t
  sides := fun t => B.side (S t) t
  q := B.q
  gauge := B.gauge
  features := fun i => B.row i.val
  tree := B.tree
  h := fun w => B.price.get 1 15 (codeNo w)
  out := R.out
  label := R.label
  tags := fun w => B.tags.get [] 15 (codeNo w)
  freeGauge := fun w => B.freeGauge.get 0 15 (codeNo w)
  free := B.free
  d := B.graph
  p := B.masks
  strict := false
  u := R.copies
  values := fun i => R.values i _
  policy := fun t => ⟨(S t).k,B.packing.offset⟩
  move := ⟨20,B.copyLayout,fun i a => copyZ B.phi B.copyH B.copyS B.copyG 10 10 i.val a.val,
    R.dest,R.tag⟩

abbrev sourceWith (B : Bank) (R : RowSide shape) : Source := sourceOf shape B R

/-- **The base of the packet, for every bank.** -/
def source (B : Bank) : Source := sourceWith B (blank shape)

variable (B : Bank) (R : RowSide shape)

theorem index_ok : (sourceWith B R).indexOK = true := decide_eq_true ⟨rfl,shape_valid⟩
theorem source_index : (source B).indexOK = true := index_ok B _
theorem source_pinned : pinned (sourceWith B R) = true := (pinned_iff _).mpr fun _ => rfl
theorem source_ranks : ((sourceWith B R).shapes false).r = 14 ∧
    ((sourceWith B R).shapes true).r = 12 := shape_ranks
theorem source_strict : (sourceWith B R).strict = false := rfl

/-! ### One store for graph and masks -/

/-- What the joined scan asks of a packet and its store, apart from the scan itself. -/
structure Joined (x : Source) (J : Joint) : Prop where
  agree : Agree x.d (tables J.store)
  linked : Linked x.p J
  loose : x.strict = false

theorem agree : Agree (sourceWith B R).d (tables B.joint.store) :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem linked : Linked (sourceWith B R).p B.joint := linked_plan B.joint _

theorem joined : Joined (sourceWith B R) B.joint := ⟨agree B R,linked B R,rfl⟩

/-! ### The packet -/

abbrev gauge : Gauge.Packet := (sourceWith B R).gaugePacket (index_ok B R)
abbrev input : Sharded.Input := Gauge.input (gauge B R)

/-- The three premises in the form that `join_accept` takes them. -/
theorem packet_joined :
    let s := (sourceWith B R).packet (index_ok B R)
    Agree s.d (tables B.joint.store) ∧ Linked s.p B.joint ∧ s.strict = false :=
  ⟨agree B R,linked B R,rfl⟩

/-! ### Reads by code number: no index is evaluated -/

theorem price_code (i : Fin 23714) :
    (sourceWith B R).h (PayShard.code i) = B.price.get 1 15 i.val :=
  congrArg (B.price.get 1 15) (codeNo_code i)

theorem tags_code (i : Fin 23714) :
    (sourceWith B R).tags (PayShard.code i) = B.tags.get [] 15 i.val :=
  congrArg (B.tags.get [] 15) (codeNo_code i)

theorem gauge_code (i : Fin 23714) :
    (sourceWith B R).freeGauge (PayShard.code i) = B.freeGauge.get 0 15 i.val :=
  congrArg (B.freeGauge.get 0 15) (codeNo_code i)

end Base
