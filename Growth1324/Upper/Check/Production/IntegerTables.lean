import Growth1324.Upper.Check.Rows.Decode.BankDecoder
import Growth1324.Upper.Check.Production.PaymentTables
import Growth1324.Upper.Check.Production.Raw.RawRowWindows
import Growth1324.Upper.Check.Contours.Close.ComputedPlan

/-! The production packet as one function of integer tables.

`Tables` holds each table once. What can be computed from another table is computed: the
graph words, the masks, the coefficients of both tiers, the free map, the copy layout, the
major columns of the reserve basis, the feature cache and the rounded pairs. So two consumers
cannot read two copies.

`packet X` is the packet of the row decoder, and `bank X` is the bank of the raw checks. Both
read `X` and nothing else. No table occurs in this file and nothing is evaluated. -/

namespace PacketJoin
open Assembly Graph.Binding Graph.Binding.KeyPack Word22
open PayTab (Tab)
open Decode (Files RestTier shapeOf shape_valid mapZ)

/-! ### What is stored -/

/-- One tier of the site side. Products are lane first. -/
structure TierTables where
  close : TableCodec.Bank
  direct : TableCodec.Bank
  up : TableCodec.Bank
  /-- Token digits, the upward digit and the outputs of each site and reserve. -/
  fold : TableCodec.Bank
  /-- Packed constants of the close rule. No close word is stored. -/
  kit : CloseRule.Kit
  offsets : ℕ
  mask : ℕ
  blank : ℕ
  root : ℕ
  weights : Tab ℤ

structure Tables where
  /-- Rows, outputs, copies, labels and the coefficient file. -/
  files : Files
  /-- The only feature table, 26 fields a site. -/
  φ : TableCodec.Bank
  tier : Bool → TierTables
  walks : Tab (PayWalk.Walk 16796)
  stateRank : Tab ℕ
  stateWord : Tab ℕ
  stateNode : Tab (List ℕ)
  stateCount : ℕ
  cc : ℕ
  cap : ℕ
  ns : List ℕ
  tree : Folded.Order.Tree
  /-- By `PayShard.code` number. -/
  price : Tab ℤ
  tags : Tab (List ℕ)
  freeGauge : Tab ℤ
  /-- Blocks of the keys, each next to the mask of its block. -/
  one : Tab ℕ
  oct : Tab ℕ
  /-- One owner key for each row, 32 bits. -/
  owner : Decode.File
  columns : PayShare.Columns

noncomputable section
variable (X : Tables)

/-! ### Graph and masks from the edge records -/

/-- Use mask, copy mask, tier bit and owner. -/
def tag (b : ℕ) : ℕ :=
  P9Leaf.force (Decode.edge X.files b) fun e =>
    Nat.add (Nat.add (Decode.useE e) (Nat.mul 256 (Decode.uscE e)))
      (Nat.add (cond (Decode.tierE e) 65536 0)
        (Nat.mul 131072 (P9Leaf.field 32 (X.owner.get 4 b) 0)))

/-- The word that the key scan reads for row `b`: the decoded graph word, then the tag. -/
def rowJ (b : ℕ) : ℕ :=
  strict b fun b => Nat.add (Decode.rowWord X.files b) (Nat.mul (Nat.pow 2 176) (tag X b))

/-- An absent key word consists of ones and names no row. -/
def joint : Joint where
  one := fun i => strict i fun i => X.one.get (2^193-1) 19 i
  oct := fun a => strict a fun a => X.oct.get (2^312-1) 19 a
  row := rowJ X

/-! ### States and prices -/

def rank (s : Contour.State) : ℕ :=
  X.stateRank.get X.stateCount 20 (Base.number (Contour.suffix s.val))

def read (i : ℕ) : Contour.State := Base.stateOf (Base.letters 20 (X.stateWord.get 0 15 i) [])

def dir : ContourParts.Directory := ⟨X.stateCount,rank X,read X⟩

def node (i j : ℕ) : ℕ := (X.stateNode.get [] 15 i)[j]?.getD 0

/-- A value outside the range is read as zero and not reduced to another weight. -/
def q : ExactGap.Weights := fun s =>
  let n := node X (rank X s) 0
  if h : n < 805306368 then ⟨n,h⟩ else ⟨0,by decide⟩

def gauge (s : Contour.State) : ℕ := node X (rank X s) 1

def price (w : Graph.Word) : ℤ := X.price.get 1 15 (Base.codeNo w)
def tags (w : Graph.Word) : List ℕ := X.tags.get [] 15 (Base.codeNo w)
def freeGauge (w : Graph.Word) : ℤ := X.freeGauge.get 0 15 (Base.codeNo w)

/-! ### Free map and copies from the coefficient file -/

def free : FreeRound.MapF where
  tf := fun j i => if i.val < 20 then mapZ X.files (34807+20*i.val+j.val) else 0
  vf := Decode.vec64 (Decode.embed X.files 35207)
  wf := fun j => Decode.vec64 (Decode.embed X.files (35214+7*j.val))
  hf := fun i j => mapZ X.files (42356+20*i.val+j.val)
  sigma := fun j => mapZ X.files (42756+j.val)
  bf := 2

/-- Row `i` of the copy norm on fields 10 to 19: ten projections, then the diagonal. -/
def copyRow (i j : ℕ) : ℤ :=
  if i < 10 then mapZ X.files (42136+10*i+j)
  else if i-10 = j then mapZ X.files (42236+j) else 0

def copyU (i a : ℕ) : ℤ :=
  (Packed.total 10 (fun j => mapZ X.files (42256+10*a+j) * TableCodec.phi X.φ i (10+j)) +
    2^39) / 2^40

def copyZ (i a : ℕ) : ℚ :=
  if a < 10 then (copyU X i a : ℚ) / 2^40
  else ((2^40 * TableCodec.phi X.φ i a -
      Packed.total 10 fun d => mapZ X.files (42136+10*d+(a-10)) * copyU X i d : ℤ) : ℚ) /
    ((2^40 * mapZ X.files (42236+(a-10)) : ℤ) : ℚ)

def copyPick : Fin 10 ↪ Fin 26 :=
  ⟨fun j => ⟨10+j.val,by omega⟩,fun i j e => Fin.ext (by
    have h : 10+i.val = 10+j.val := congrArg Fin.val e
    omega)⟩

def copyLayout : CopyZ.Layout 20 where
  h := 40
  g := 40
  e := 40
  beta := 59
  H := fun i j => if 10 ≤ j.val ∧ j.val < 20 then copyRow X i.val (j.val-10) else 0
  V := Decode.vec64 (Decode.embed X.files 32112)
  k := 10
  pick := copyPick
  cap := fun _ => 2^58
  t := 319
  b := 2^122
  C := fun j => Packed.pack 320 40 (Packed.mirror 20 fun i => copyRow X i j.val)

def move : Unified.Move where
  m := 20
  layout := copyLayout X
  z := fun i a => copyZ X i.val a.val
  dest := fun b s => Decode.copyG X.files b s
  label := fun _ => 0

/-! ### One tier -/

abbrev dims (t : Bool) : Intake.Shape := shapeOf t

/-- The close word of a site, computed from its features. -/
def closeWord (t : Bool) (i : ℕ) : ℕ := CloseRule.rule (X.tier t).kit X.φ i

/-- What the row files do not supply for one tier. The rows are the codec's rows, and the
plan takes its close words from the rule. -/
def restTier (t : Bool) : RestTier (dims t) where
  pack := CloseRule.plan (dims t).m (X.tier t).offsets (X.tier t).mask (X.tier t).blank
    (X.tier t).root (closeWord X t)
  X := fun z l => TableCodec.field (X.tier t).fold (dims t).m z.2.val z.1.val
    ((dims t).m+1+((dims t).flat l).val)
  word := fun i => TableCodec.checkpoint (X.tier t).fold (dims t).m i.val
  w := 90
  row := fun z => TableCodec.rowOf X.φ (X.tier t).close (X.tier t).direct (X.tier t).up
    (X.tier t).fold (dims t).k (dims t).m z.val
  basisX := fun s j i => if j.val/6 = s.val then TableCodec.phi X.φ i.val (20+j.val%6) else 0
  basisY := fun s j i =>
    FreeRound.dot (Decode.extraZ X.files s j) fun q => TableCodec.phi X.φ i.val q.val

/-! ### The packet -/

def features (i : ℕ) : List ℕ := TableCodec.natRow X.φ 26 i

def rest : Decode.Rest where
  tier := restTier X
  q := q X
  gauge := gauge X
  features := fun i => features X i.val
  tree := X.tree
  h := price X
  tags := tags X
  freeGauge := freeGauge X
  free := free X
  blocks := (KeyPack.tables (joint X).store).blocks
  move := move X

/-- **The packet.** Its row values, outputs, copies and labels come from the row decoder. -/
abbrev packet : Gauge.Packet := Decode.gaugePacket X.files (rest X)
abbrev input : Sharded.Input := Gauge.input (packet X)

/-! ### The bank of the raw checks -/

/-- The sheet without its rows, in explicit fields. -/
def core (t : Bool) : RawJoin.Core where
  k := (dims t).k
  r := (dims t).r
  m := (dims t).m
  l := (dims t).l
  t := 30
  z := 40
  pick := (dims t).pick (Bool.and_eq_true_iff.mp (shape_valid t)).1
  idx := (dims t).idx (Bool.and_eq_true_iff.mp (shape_valid t)).2
  A := Decode.tableZ X.files t
  H := fun i c => Decode.gaugeH X.files t i.val (c.1.val*Decode.colsOf t+c.2.val)
  Z := fun i c => Decode.gaugeY X.files t i.val (c.1.val*Decode.colsOf t+c.2.val)
  dual := fun c => Decode.gaugeE X.files t (c.1.val*Decode.colsOf t+c.2.val)
  c := Decode.constZ X.files t

/-- `near` and `up` use the features at `RawJoin.rim` (site 16787). Each close lane has
its own value, so no premise about equal lanes is needed. -/
def head (t : Bool) : RawJoin.Head (core X t) where
  a := 162
  w := 2*(dims t).m+1
  bias := 2^161
  modes := TableCodec.modes (dims t).m
  offsets := (X.tier t).offsets
  mask := (X.tier t).mask
  zero := (X.tier t).blank
  root := (X.tier t).root
  scale := fun c => Decode.gaugeS X.files t (c.1.val*Decode.colsOf t+c.2.val)
  room := 90
  near := fun l r => Packed.rd 60 .nearest
    (TableCodec.dotAt X.φ (X.tier t).close (dims t).k RawJoin.rim.val r.val l.val)
  up := fun r => Packed.rd 30 .up (TableCodec.upAt X.φ (X.tier t).up RawJoin.rim.val r.val)

def side (t : Bool) : RawJoin.Side (core X t) :=
  let y := Decode.side X.files t
  ⟨y.r,y.g,y.a,y.h,y.inv,⟨y.t,y.wc,y.cap,y.C,y.u,y.b,y.H⟩,⟨y.readT,y.readW,y.readC⟩,y.mode⟩

def basis (t : Bool) : BasisZ.Tables 16796 (core X t).l :=
  ⟨0,40,2^42,2^100,Decode.extraF,Decode.extraZ X.files,(restTier X t).basisX,
    (restTier X t).basisY⟩

/-- The rounded pairs are the close and direct banks. -/
def mat (t : Bool) : PayTab.Mat :=
  ⟨(X.tier t).weights,Tab.fill (fun p => ((X.tier t).close.int p,(X.tier t).direct.int p))
    (Nat.log2 ((dims t).m*(8*(dims t).k))+1) 0⟩

def policy (t : Bool) : Coefficient.Policy := ⟨Decode.colsOf t,(Decode.policyOffset : ℕ)⟩

/-- The tier records are computed. No stored record is compared. -/
def record (t : Bool) : BatchZ.TierK :=
  RawJoin.record t (core X t).r (side X t).constants.u (side X t).constants.t (side X t).r
    (policy t)

/-- **The tables as the raw checks read them.** -/
def bank : RawJoin.Bank where
  core := core X
  head := head X
  side := side X
  basis := basis X
  mats := mat X
  tiers := record X
  policy := policy
  features := features X
  rows := Tab.fill (features X) 15 0
  walks := X.walks
  q := q X
  gauge := gauge X
  h := price X
  tags := tags X
  freeGauge := freeGauge X
  free := free X
  tree := X.tree
  dir := dir X
  joint := joint X
  lab := Decode.labcAt X.files
  out := fun b s => Decode.vec (Decode.outW X.files b s)
  label := fun l => Decode.vec (Decode.labelW X.files l)
  copy := Decode.copies X.files
  move := move X
  columns := X.columns
  cc := X.cc
  cap := X.cap
  ns := X.ns

abbrev cache : PayTab.TreeCache (input X) := (bank X).cache (packet X)

end
end PacketJoin
