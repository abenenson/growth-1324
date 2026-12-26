import Growth1324.Upper.Check.Receipts.Receipts
import Growth1324.Upper.Check.Keys.JoinedReceipts

/-! Evidence checks on raw tables, before any packet exists.

`Bank` holds the integer tables. `Raw T` states each check on them and mentions no packet.
`Pins p T` lists the equations between a packet and the tables, one address at a time and
only at addresses that a check reads. A packet that meets the pins inherits every check. -/

namespace RawJoin
open Assembly Sharded PayTab Graph.Binding
open Folded.Order.Arithmetic (Slice positiveOK squareRoom result amount)

/-! ### Address maps between two sets of dimensions -/

def col {k k' : ℕ} (h : k = k') (j : Col k) : Col k' := (j.1,Fin.cast h j.2)

def lane {r r' k k' : ℕ} (hr : r = r') (hk : k = k') : Lane r k → Lane r' k' :=
  Sum.map (Fin.cast hr) (col hk)

def key {k k' l l' : ℕ} (hk : k = k') (hl : l = l') :
    Col k ⊕ Unit ⊕ Fin l → Col k' ⊕ Unit ⊕ Fin l' :=
  Sum.map (col hk) (Sum.map id (Fin.cast hl))

def wide {k k' l l' : ℕ} (hk : k = k') (hl : l = l') : Fin k ⊕ Fin l → Fin k' ⊕ Fin l' :=
  Sum.map (Fin.cast hk) (Fin.cast hl)

theorem col_id {k : ℕ} (j : Col k) : col rfl j = j := rfl

theorem lane_id {r k : ℕ} (j : Lane r k) : lane rfl rfl j = j := by cases j <;> rfl

theorem key_id {k l : ℕ} (j : Col k ⊕ Unit ⊕ Fin l) : key rfl rfl j = j := by
  rcases j with _ | _ | _ <;> rfl

theorem wide_id {k l : ℕ} (j : Fin k ⊕ Fin l) : wide rfl rfl j = j := by cases j <;> rfl

/-! ### Raw tables of one tier -/

/-- Dimensions and matrices. Slot rows, close words and the reserve words are absent. -/
structure Core where
  k : ℕ
  r : ℕ
  m : ℕ
  l : ℕ
  t : ℕ
  z : ℕ
  pick : Fin k ↪ Fin 26
  idx : Fin m ≃ Lane r k
  A : Col k → Col k → ℤ
  H : Fin r → Col k → ℤ
  Z : Fin r → Col k → ℤ
  dual : Col k → ℤ
  c : Fin 8 → Fin 26 → ℤ

def noSlice : Slice := ⟨0,0,0,fun _ => 0,fun _ => .down,0,0,0,0,0⟩

def noPlan : Folded.Order.Plan := ⟨0,0,0,fun _ => .down,0,0,0,0,fun _ _ => 0⟩

/-- The existing checkers take a tier. Every field that they do not read is blank here. -/
def Core.tier (c : Core) : Tier 16796 :=
  ⟨c.k,c.r,c.m,c.l,c.pick,c.idx,noPlan,c.A,c.H,c.Z,fun _ => 0,c.dual,c.z,fun _ _ => 0,
    fun _ _ => noSlice,fun _ _ => ⟨noSlice,noSlice,noSlice⟩,fun _ => 0,c.t,0,c.c,
    fun _ => ⟨noSlice,noSlice,⟨[],fun _ => 0,0,0,0⟩⟩,fun _ _ => 0,fun _ _ => 0⟩

/-- The numbers of the packed plan, and the 8 rows at the close of the fixed state. -/
structure Head (c : Core) where
  a : ℕ
  w : ℕ
  bias : ℤ
  modes : ℕ → Packed.Mode
  offsets : ℕ
  mask : ℕ
  zero : ℕ
  root : ℕ
  scale : Col c.k → ℤ
  room : ℕ
  near : Fin c.m → Fin 8 → ℤ
  up : Fin 8 → ℤ

def Head.plan {c : Core} (h : Head c) : Folded.Order.Plan :=
  ⟨h.a,h.w,h.bias,h.modes,h.offsets,h.mask,h.zero,h.root,fun _ _ => 0⟩

/-- The header test with the close values read from two short tables. -/
def Head.check {c : Core} (h : Head c) (B : Folded.Order.Book) : Bool :=
  decide (Fused.rootOK h.plan = true ∧ positiveOK h.scale c.dual = true ∧
    Fintype.card (Fin c.r) + 8 * Fintype.card (Fin c.k) ≤ 174 ∧
    (∀ l : Fin c.m, Fused.startOK h.plan SiteIndex.numbering B l.val .nearest
      (fun z => h.near l z.1) = true) ∧
    Fused.startOK h.plan SiteIndex.numbering B (2*c.m) .up (fun z => h.up z.1) = true ∧
    (2*c.m < h.w ∧ squareRoom (30+h.a) c.m h.room = true))

/-- Block and read constants. The two basis tables are arguments of the check. -/
structure Side (c : Core) where
  r : ℕ
  g : ℕ
  a : ℕ
  h : ℕ
  inv : Fin 26 → Option (Fin c.k)
  constants : BlockZ.TablesZ c.tier
  words : ReadZ.Words c.tier
  mode : Bool

def Side.data {c : Core} (w : Side c) (T : BasisZ.Tables 16796 c.l) : BlockZ.Data c.tier :=
  Unified.data (D := c.tier) ⟨w.r,w.g,w.a,T.σR,T.R,⟨w.h,T.σF,T.F,w.inv⟩,w.constants,w.words,w.mode⟩

def Side.check {c : Core} (w : Side c) (T : BasisZ.Tables 16796 c.l)
    (P : Coefficient.Policy) : Bool :=
  BlockZ.ready c.tier (w.data T) w.constants P &&
    ReadZ.ready c.tier (w.data T) ⟨w.h,T.σF,T.F,w.inv⟩ w.constants w.words w.mode

/-- The tier record as a function of five numbers and the policy. -/
def record (t : Bool) (m u s r : ℕ) (P : Coefficient.Policy) : BatchZ.TierK :=
  let n := 2*m+2*m-1
  ⟨t, ⟨u, m, Packed.base ((u+1)*(2*m-1)), BlockZ.bias u n,
      BlockZ.mask u n (BlockZ.middle m) (fun _ => u), BlockZ.target u n (BlockZ.middle m)⟩,
    s, r, P.width, P.offset, BlockZ.bias s 26,
    BlockZ.mask s 26 (fun _ => true) (fun i => BlockZ.bits P r (BlockZ.index i)),
    BlockZ.target s 26 (fun _ => true), BlockZ.word s (BlockZ.lo P r), -Packed.base (r+1)⟩

/-! ### All raw tables -/

structure Bank where
  core : Bool → Core
  head : (t : Bool) → Head (core t)
  side : (t : Bool) → Side (core t)
  basis : (t : Bool) → BasisZ.Tables 16796 (core t).l
  mats : Bool → Mat
  tiers : Bool → BatchZ.TierK
  policy : Bool → Coefficient.Policy
  /-- Feature lists by site number, as the packet holds them. -/
  features : ℕ → List ℕ
  /-- Feature lists of the cache. -/
  rows : Tab (List ℕ)
  walks : Tab (PayWalk.Walk 16796)
  q : ExactGap.Weights
  gauge : Contour.State → ℕ
  h : Graph.Word → ℤ
  /-- The payment tables `tags`, `freeGauge` and `free` serve the packet only. No raw check
  above reads them. -/
  tags : Graph.Word → List ℕ
  freeGauge : Graph.Word → ℤ
  free : FreeRound.MapF
  tree : Folded.Order.Tree
  dir : ContourParts.Directory
  joint : KeyPack.Joint
  lab : ℕ → Bool
  out : ℕ → ℕ → FreeRound.Vec
  label : ℕ → FreeRound.Vec
  copy : CopiesInt
  move : Unified.Move
  columns : PayShare.Columns
  cc : ℕ
  cap : ℕ
  ns : List ℕ

variable (T : Bank)

/-- The square rank of each tier: 12 coarse, 14 fine. -/
def ranks (t : Bool) : ℕ := if t then 12 else 14

/-- Pins alone accept a packet and tables with the same wrong rank. This check does not. -/
def Bank.rankOK : Bool := decide (∀ t, (T.core t).r = ranks t)

def Bank.graph : Tables := KeyPack.tables T.joint.store
def Bank.plan : Mask.Plan := T.joint.plan T.lab

def Bank.book : Folded.Order.Book :=
  ContourBinding.withPrices ⟨fun s => (T.q s).val,T.gauge,fun _ => 0,fun _ => none,
    fun i => T.features (SiteIndex.rank i).val⟩ (fun w => (T.h w).toNat)

def Bank.signed (i : Fin 16796) (j : Fin 26) : ℤ :=
  (((T.rows.get [] 15 i.val)[j.val]?.getD 0 : ℕ) : ℤ) - 2^42

def Bank.rowOK (i : Fin 16796) : Bool := decide (T.rows.get [] 15 i.val = T.features i.val)

def Bank.siteOK (i : Fin 16796) : Bool :=
  let f := Coefficient.unpack (T.signed i)
  BoundaryParts.transferAt (T.policy true) (Unified.transfer T.move) f i &&
    decide (∀ t, Coefficient.siteOK (T.policy t) f = true)

def Bank.destination (i : Fin 392348) : Bool :=
  PayCheck.every fun s : Fin 8 =>
    if CopyZ.requested T.plan i s then
      CopyZ.compareZ (T.policy true) (Unified.transfer T.move) T.move.layout (T.out i s)
        (T.move.dest i s) (T.copy.dest i s)
    else true

def Bank.tag (l : Fin 6919) : Bool :=
  if CopyZ.marked T.plan l then
    CopyZ.fits T.move.layout (T.label l) &&
      CopyZ.compareZ (T.policy true) (Unified.transfer T.move) T.move.layout (T.label l)
        (T.move.label l) (T.copy.label l)
  else true

/-! ### The checks -/

structure RawReady (T : Bank) : Prop where
  rows : ∀ j : Fin 5, window T.rowOK j.val = true
  cells : ∀ t, SliceGuard.Runs (matOK (T.core t).tier (T.mats t))

structure RawFixed (T : Bank) : Prop where
  header : ∀ t, (T.head t).check T.book = true
  zeros : ∀ j : Fin 26, j ≠ 0 → j.val < 20 → T.move.layout.V j = 0

structure RawWork (T : Bank) : Prop where
  sides : ∀ t, (T.side t).check (T.basis t) (T.policy t) = true
  copy : (CopyZ.ready T.move.layout &&
    decide (∀ j, (T.side false).constants.wc ≤ T.move.layout.cap j)) = true
  records : ∀ t, decide (T.tiers t = record t (T.core t).r (T.side t).constants.u
    (T.side t).constants.t (T.side t).r (T.policy t)) = true
  destinations : ∀ j, j < 96 → window T.destination j = true
  labels : ∀ j, j < 2 → window T.tag j = true

/-- Eleven groups of the evidence on raw tables. No packet occurs. -/
structure Raw (T : Bank) : Prop where
  path : ContourParts.Receipts T.book T.tree T.dir T.cc T.ns
  pos : 0 < T.cap
  ready : RawReady T
  fixed : RawFixed T
  sites : ∀ j : Fin 5, window T.siteOK j.val = true
  packed : ∀ t, BasisZ.check (T.basis t) T.columns = true
  extra : ∀ t, ∀ j : Fin 5,
    window (ExtraZ.siteOK SiteIndex.numbering T.q (T.basis t) 40) j.val = true
  seed : ∀ j, j < 6 →
    window (fun i => PayShard.seedAt T.graph T.plan (PayShard.code i)) j = true
  keys : ∀ j, j < 128 → shardOK (keyOK T.graph) j = true
  masks : ∀ j, j < 96 → Mask.part T.graph T.plan false j = true
  work : RawWork T

/-! ### Pins: equations between a packet and the tables, address by address -/

structure CorePins (s : Gauge.Sheet) (c : Core) : Prop where
  k : s.k = c.k
  r : s.r = c.r
  m : s.m = c.m
  l : s.l = c.l
  t : s.t = c.t
  z : s.z = c.z
  pick : ∀ j, s.pick j = c.pick (Fin.cast k j)
  idx : ∀ j, lane r k (s.idx j) = c.idx (Fin.cast m j)
  A : ∀ i j, s.A i j = c.A (col k i) (col k j)
  H : ∀ i j, s.H i j = c.H (Fin.cast r i) (col k j)
  Z : ∀ i j, s.Z i j = c.Z (Fin.cast r i) (col k j)
  dual : ∀ j, s.dual j = c.dual (col k j)
  c : ∀ i j, s.c i j = c.c i j

structure BasisPins {l l' : ℕ} (h : l = l') (a : BasisZ.Tables 16796 l)
    (b : BasisZ.Tables 16796 l') : Prop where
  σF : a.σF = b.σF
  σR : a.σR = b.σR
  βX : a.βX = b.βX
  βY : a.βY = b.βY
  F : ∀ r j i, a.F r j i = b.F r (Fin.cast h j) i
  R : ∀ r j i, a.R r j i = b.R r (Fin.cast h j) i
  X : ∀ r j i, a.X r j i = b.X r (Fin.cast h j) i
  Y : ∀ r j i, a.Y r j i = b.Y r (Fin.cast h j) i

/-- The site closed by the fixed state. The header reads 8 rows, all at this site. -/
def rim : Fin 16796 := SiteIndex.numbering (Contour.finish Folded.Order.ao)

/-- Modes are read below `8 w`. Close words are not read. -/
structure HeadPins (s : Gauge.Sheet) (c : Core) (h : Head c) (e : CorePins s c) : Prop where
  a : s.pack.a = h.a
  w : s.pack.w = h.w
  bias : s.pack.bias = h.bias
  modes : ∀ j, j < h.w*8 → s.pack.modes j = h.modes j
  offsets : s.pack.offsets = h.offsets
  mask : s.pack.mask = h.mask
  zero : s.pack.zero = h.zero
  root : s.pack.root = h.root
  scale : ∀ j, s.a j = h.scale (col e.k j)
  room : s.w = h.room
  near : ∀ (l : Fin s.m) (r : Fin 8), let a := RowSource.fetch (Gauge.deck s) (r,rim)
    result (RowSource.closeAt a (a.picks.get l)) 60 = h.near (Fin.cast e.m l) r
  up : ∀ r : Fin 8, amount s.t (RowSource.budget (RowSource.fetch (Gauge.deck s) (r,rim))) = h.up r

structure SidePins (s : Gauge.Sheet) (y : Gauge.Layout s) (c : Core) (w : Side c)
    (e : CorePins s c) : Prop where
  r : y.r = w.r
  g : y.g = w.g
  a : y.a = w.a
  h : y.h = w.h
  inv : ∀ i, (y.inv i).map (Fin.cast e.k) = w.inv i
  t : y.constants.t = w.constants.t
  wc : y.constants.wc = w.constants.wc
  cap : ∀ j, y.constants.cap j = w.constants.cap (key e.k e.l j)
  C : ∀ i j, y.constants.C i j = w.constants.C i (key e.k e.l j)
  u : y.constants.u = w.constants.u
  b : y.constants.b = w.constants.b
  H : ∀ j, y.constants.H j = w.constants.H (col e.k j)
  wt : y.words.t = w.words.t
  wwc : y.words.wc = w.words.wc
  wC : ∀ i j, y.words.C i j = w.words.C i (wide e.k e.l j)
  mode : y.mode = w.mode

/-- Copies are read at requested rows and marked labels only. -/
structure MovePins (x y : Unified.Move) : Prop where
  m : x.m = y.m
  h : x.layout.h = y.layout.h
  g : x.layout.g = y.layout.g
  e : x.layout.e = y.layout.e
  beta : x.layout.beta = y.layout.beta
  H : ∀ i j, x.layout.H i j = y.layout.H (Fin.cast m i) j
  V : ∀ j, x.layout.V j = y.layout.V j
  k : x.layout.k = y.layout.k
  pick : ∀ j, x.layout.pick j = y.layout.pick (Fin.cast k j)
  cap : ∀ j, x.layout.cap j = y.layout.cap (Fin.cast k j)
  t : x.layout.t = y.layout.t
  b : x.layout.b = y.layout.b
  C : ∀ j, x.layout.C j = y.layout.C (Fin.cast k j)
  z : ∀ i j, x.z i j = y.z i (Fin.cast m j)

/-- Only the ranges that the graph checks read. -/
structure GraphPins (d : Tables) (p : Mask.Plan) (T : Bank) : Prop where
  agree : Agree d T.graph
  linked : KeyPack.Linked p T.joint
  lab : ∀ l, l ≤ 6918 → p.labc l = T.lab l

/-- Equations only. States are read through the directory, prices at the 23714 codes and
features at the 16796 sites. No verdict occurs. -/
structure Pins (p : Gauge.Packet) (T : Bank) : Prop where
  core : ∀ t, CorePins (p.sheets t) (T.core t)
  basis : ∀ t, BasisPins (core t).l (p.sheets t).basis (T.basis t)
  head : ∀ t, HeadPins (p.sheets t) (T.core t) (T.head t) (core t)
  side : ∀ t, SidePins (p.sheets t) (p.layout t) (T.core t) (T.side t) (core t)
  width : ∀ t, (p.policy t).width = (T.policy t).width
  offset : ∀ t, (p.policy t).offset = (T.policy t).offset
  features : ∀ i, p.features (SiteIndex.unrank i) = T.features i.val
  q : ∀ s, ContourParts.hit T.dir s = true → p.q s = T.q s
  gauge : ∀ s, ContourParts.hit T.dir s = true → p.gauge s = T.gauge s
  h : ∀ i, p.h (PayShard.code i) = T.h (PayShard.code i)
  tree : p.tree = T.tree
  graph : GraphPins p.d p.p T
  strict : p.strict = false
  move : MovePins p.move T.move
  out : ∀ (i : Fin 392348) (s : Fin 8), CopyZ.requested T.plan i s →
    ∀ j, p.out i s j = T.out i s j
  dest : ∀ (i : Fin 392348) (s : Fin 8), CopyZ.requested T.plan i s →
    p.move.dest i s = T.move.dest i s ∧ p.u.dest i s = T.copy.dest i s
  label : ∀ l : Fin 6919, CopyZ.marked T.plan l → (∀ j, p.label l j = T.label l j) ∧
    p.move.label l = T.move.label l ∧ p.u.label l = T.copy.label l

/-- The cache of the evidence is read from the raw trees. -/
def Bank.cache (T : Bank) (p : Gauge.Packet) : TreeCache (Gauge.input p) :=
  ⟨T.rows,T.mats,T.walks⟩

/-- The payment, range, walk-chain and row-window premises are kept in packet form.
`Gauge.windows_bank` supplies the windows from raw rows. -/
structure Later (p : Gauge.Packet) (T : Bank) : Prop where
  paid : PaySite.Paid (Gauge.input p) (T.cache p) T.columns
  ranges : ∀ t j, PayBranch.Full (Gauge.bundle p) (T.cache p) t j
  chains : ∀ t, TierWalk.Chain (Gauge.input p) t T.dir.size T.cap 0
    (TierWalk.startStack (Gauge.input p) t)
  windows : ∀ j, j < 384 → BatchZ.subwindowK (Unified.blocks (Gauge.packet p))
    (Unified.reads (Gauge.packet p)) T.tiers j = true

end RawJoin
