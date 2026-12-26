import Growth1324.Upper.Check.Production.TableReaders
import Growth1324.Upper.Check.Keys.LiteralTables
import Growth1324.Upper.Check.Payments.Labels.LabelIndex
import Growth1324.Upper.Check.Receipts.Receipts

/-! Raw tables of the packet and the readers that decode them.

A `Bank` holds tables only: `Tab` trees, `TableCodec.Bank` numerals and one joined graph store.
No table occurs here. Everything typed is computed by the readers below. Features, matrix pairs
and graph words are each read from one place, so two consumers cannot see two copies.

`Packing` groups fold, side, copy, scale and offset parameters. The readers work
for any value. `Packing.ok` compares with the intended one. -/

namespace Base
open Intake Assembly
open PayTab (Tab)

/-! ### Packing constants -/

/-- Folded words use `a` bits per digit at spacing `stride`. The square test requires inputs of magnitude below `2^w`. The sheet rounds
upward values at `t` and expands at `z`. -/
structure Fold where
  a : ℕ
  stride : ℕ
  w : ℕ
  t : ℕ
  z : ℕ
  deriving DecidableEq

/-- `SideData` of a tier. All caps are `cap`. -/
structure Side where
  r : ℕ
  g : ℕ
  a : ℕ
  h : ℕ
  t : ℕ
  wc : ℤ
  cap : ℤ
  u : ℕ
  b : ℕ
  readT : ℕ
  readW : ℤ
  deriving DecidableEq

/-- The copy layout. -/
structure Copy where
  h : ℕ
  g : ℕ
  e : ℕ
  beta : ℕ
  cap : ℤ
  t : ℕ
  b : ℕ
  deriving DecidableEq

/-- Scales and biases of the expansion tables. -/
structure Scales where
  sigmaF : ℕ
  sigmaR : ℕ
  betaX : ℤ
  betaY : ℤ
  deriving DecidableEq

structure Packing where
  fold : Fold
  side : Side
  copy : Copy
  scales : Scales
  offset : ℤ
  deriving DecidableEq

/-- The intended values, for both tiers. -/
def layout : Packing :=
  ⟨⟨162,192,90,30,40⟩,⟨39,40,40,0,127,2^58,2^58,319,2^122,127,2^58⟩,
    ⟨40,40,40,59,2^58,319,2^122⟩,⟨0,40,2^42,2^100⟩,2⟩

def Packing.ok (p : Packing) : Bool := decide (p = layout)

theorem Packing.exact (p : Packing) : p.ok = true ↔ p = layout := decide_eq_true_iff

/-! ### Raw tables -/

/-- One tier. Signed 64-bit rows are numerals offset by `2^63` in each field. -/
structure TierBank where
  /-- `8k` rows of `8k` fields. -/
  A : Tab ℕ
  H : Tab ℕ
  Z : Tab ℕ
  sigma : ℕ
  eta : ℕ
  /-- Seven upward entries for each reserve. -/
  up : TableCodec.Bank
  /-- Token digits, the upward digit and the outputs of each site and reserve. -/
  fold : TableCodec.Bank
  /-- Close words by finish site. -/
  groups : TableCodec.Bank
  offsets : ℕ
  mask : ℕ
  zero : ℕ
  root : ℕ
  /-- The matrix cache, lane first. -/
  weights : Tab ℤ
  rounded : Tab (ℤ × ℤ)
  /-- Packed columns of the row test, and the columns of the square test. -/
  sideC : Tab ℤ
  sideH : Tab ℤ
  sideDepth : ℕ
  /-- Distinct read columns, and the 5-bit number of the column at each key. -/
  pool : Tab ℤ
  ref : ℕ
  constants : BatchZ.TierK

structure Bank where
  packing : Packing
  tier : Bool → TierBank
  /-- Rows of 26 natural numbers by site number, offset by `2^42`. -/
  features : Tab (List ℕ)
  walks : Tab (PayWalk.Walk 16796)
  /-- Preorder rank by spelling, spelling by rank, and one record a state. -/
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
  /-- The free map. -/
  tf : Tab ℕ
  vf : ℕ
  wf : Tab ℕ
  hf : Tab ℕ
  freeSigma : ℕ
  bf : ℤ
  /-- One store for blocks, rows and masks. `labels` has one bit a label. -/
  joint : Graph.Binding.KeyPack.Joint
  labels : ℕ
  reserve : TableCodec.Bank
  major : TableCodec.Bank
  copyH : TableCodec.Bank
  copyS : TableCodec.Bank
  copyG : TableCodec.Bank
  copyW : TableCodec.Bank
  copyC : Tab ℤ
  wide : ℤ
  thin : ℤ
  phiWide : PayPack.Row
  phiThin : PayPack.Row
  psi : PayPack.Row

/-! ### Fields and columns -/

/-- Field `j` of a row of signed 64-bit fields. -/
def field (w j : ℕ) : ℤ := Packed.valueAt 64 j (Packed.base 63) w

def colNo {k : ℕ} (c : Col k) : ℕ := c.1.val*k + c.2.val

/-- Columns, then the gauge, then the extras. -/
def keyNo {s : Shape} : Key s → ℕ :=
  Sum.elim colNo (Sum.elim (fun _ => 8*s.k) (fun l => 8*s.k+1+l.val))

def readNo {k l : ℕ} : Fin k ⊕ Fin l → ℕ :=
  Sum.elim (fun j => j.val) (fun i => k+i.val)

/-! ### Words with a stride -/

/-- `TableCodec.wordOf` with its stride as an argument. -/
def wordAt (S t count : ℕ) (f : Packed.Vec) (m : Packed.Mode) : RowSource.Word t :=
  ⟨S,count,Vector.ofFn (fun i => (f i.val,m)),fun _ => (0,.nearest),2^(S-1-t),
    Packed.pack S count f,Packed.pack S count (fun _ => 2^(S-1-t)),
    (Packed.pack S count (fun _ => Packed.delta t m)).toNat,Packed.low S count t⟩

/-- `k` features of site `i` against one reserve of lane `l`. -/
def dotAt (φ : ℕ → ℕ → ℤ) (M : ℕ → ℤ) (k i r l : ℕ) : ℤ :=
  Packed.total k fun j => φ i j * M (8*k*l + (k*r+j))

def upAt (φ : ℕ → ℕ → ℤ) (c : TableCodec.Bank) (i r : ℕ) : ℤ :=
  φ i 0 * c.int (7*r) + Packed.total 6 fun j => φ i (20+j) * c.int (7*r+1+j)

/-- Record `z = 8*i+r` of the row table. -/
def rowAt (S t : ℕ) (φ : ℕ → ℕ → ℤ) (close direct : ℕ → ℤ) (c F : TableCodec.Bank)
    (k m z : ℕ) : RowSource.Row m t :=
  let i := z / 8
  let r := z % 8
  let x := fun j => TableCodec.field F m i r (m+1+j)
  let s := wordAt S 0 (2*m+1)
    (fun j => if j < m then x j else if j < 2*m then x (2*m-1-j) else 0) .nearest
  ⟨wordAt S 60 m (dotAt φ close k i r) .nearest,wordAt S 60 m (dotAt φ direct k i r) .nearest,
    wordAt S 30 m (fun j => (2^30-424128020) * TableCodec.field F m i r j) .nearest,s,
    Vector.ofFn (fun j => ⟨j.val,j.val,j.val,j.val⟩),
    wordAt S t 1 (fun _ => upAt φ c i r) .up,
    wordAt S 30 1 (fun _ => (2^30-424128020) * TableCodec.field F m i r m) .up,0,0,
    ⟨List.range m ++ (List.range m).reverse,x,0,s.input,
      (Packed.pack S (4*m-1) (fun _ => 2^(S-1))).toNat⟩⟩

def checkpoint (S a : ℕ) (F : TableCodec.Bank) (m i : ℕ) : ℕ :=
  (Packed.pack S (8*(2*m+1)) fun j =>
    let l := j % (2*m+1)
    let r := j / (2*m+1)
    (if l < m then TableCodec.field F m i r l
      else if l = 2*m then TableCodec.field F m i r m else 0) + 2^(a-1)).toNat

def planAt (a m offsets mask middle root : ℕ) (groups : TableCodec.Bank) : Folded.Order.Plan :=
  ⟨a,2*m+1,2^(a-1),TableCodec.modes m,offsets,mask,middle,root,
    fun s _ => groups.nat (SiteIndex.rank (Contour.finish s)).val⟩

/-- `F` is an axis or zero, and `X` reads the features themselves. -/
def basisAt (R : Scales) (φ : ℕ → ℕ → ℤ) (W Y : TableCodec.Bank) (n l : ℕ) :
    BasisZ.Tables n l :=
  ⟨R.sigmaF,R.sigmaR,R.betaX,R.betaY,
    fun s j c => if j.val/6 = s.val ∧ c.val = 20 + j.val%6 then 1 else 0,
    fun s j => TableCodec.embed W (7*(8*j.val+s.val)),
    fun s j i => if j.val/6 = s.val then φ i.val (20 + j.val%6) else 0,
    fun s j i => Y.int (n*(l*s.val+j.val)+i.val)⟩

/-- Projection `a` at site `i` on fields `w` to 19, with a rounding offset before division by `2^40`. -/
def copyU (φ : ℕ → ℕ → ℤ) (Z : TableCodec.Bank) (w i a : ℕ) : ℤ :=
  (Packed.total (20-w) (fun j => Z.int ((20-w)*a+j) * φ i (w+j)) + 2^39) / 2^40

def copyZ (φ : ℕ → ℕ → ℤ) (H σ Z : TableCodec.Bank) (w r i a : ℕ) : ℚ :=
  if a < r then (copyU φ Z w i a : ℚ) / 2^40
  else ((2^40 * φ i (w+(a-r)) -
      Packed.total r fun d => H.int ((20-w)*d+(a-r)) * copyU φ Z w i d : ℤ) : ℚ) /
    ((2^40 * σ.int (a-r) : ℤ) : ℚ)

/-! At stride 192 and 162 bits these are the pinned codec, for every table. -/

theorem word_codec (t count : ℕ) (f : Packed.Vec) (m : Packed.Mode) :
    wordAt 192 t count f m = TableCodec.wordOf t count f m := rfl

theorem row_codec (φ close direct c F : TableCodec.Bank) (k m z : ℕ) :
    rowAt 192 30 (TableCodec.phi φ) close.int direct.int c F k m z =
      TableCodec.rowOf φ close direct c F k m z := rfl

theorem checkpoint_codec (F : TableCodec.Bank) (m i : ℕ) :
    checkpoint 192 162 F m i = TableCodec.checkpoint F m i := rfl

theorem plan_codec (m offsets mask middle root : ℕ) (g : TableCodec.Bank) :
    planAt 162 m offsets mask middle root g = TableCodec.plan m offsets mask middle root g := rfl

theorem basis_codec (φ W Y : TableCodec.Bank) (n l : ℕ) :
    basisAt layout.scales (TableCodec.phi φ) W Y n l = TableCodec.basis φ W Y n l := rfl

theorem copy_codec (φ H σ Z : TableCodec.Bank) (w r i a : ℕ) :
    copyZ (TableCodec.phi φ) H σ Z w r i a = TableCodec.copyZ φ H σ Z w r i a := rfl

/-! ### States -/

/-- A leading one, then one bit a letter, an open as one. -/
def number (w : Contour.Word) : ℕ := w.foldl (fun x b => 2*x + b.toNat) 1

def letters : ℕ → ℕ → Contour.Word → Contour.Word
  | 0, _, w => w
  | f+1, x, w => if x ≤ 1 then w else letters f (x/2) (decide (x%2 = 1) :: w)

def step (s : Contour.State) (b : Bool) : Contour.State :=
  if b then Contour.advance s else Contour.enter (Contour.finish s)

/-- Read a spelling from the empty state. Every word gives a reachable state. -/
def stateOf (w : Contour.Word) : Contour.State := w.foldl step (Contour.enter Contour.start)

/-- The number of a word in `PayShard.code`. -/
def codeNo (w : Graph.Word) : ℕ := PayShard.number (Graph.labelForest w)

namespace Bank
variable (B : Bank)

/-! ### Sites and states -/

def row (i : ℕ) : List ℕ := B.features.get [] 15 i

/-- `PayTab.signed` on the shared rows. -/
def phi (i j : ℕ) : ℤ := ((B.row i)[j]?.getD 0 : ℤ) - 2^42

def rank (s : Contour.State) : ℕ :=
  B.stateRank.get B.stateCount 20 (number (Contour.suffix s.val))

def read (i : ℕ) : Contour.State := stateOf (letters 20 (B.stateWord.get 0 15 i) [])

/-- Record of a state: `q`, `g` and nine more fields that the packet does not use. -/
def node (i j : ℕ) : ℕ := (B.stateNode.get [] 15 i)[j]?.getD 0

/-- A value outside the range is read as zero and not reduced to another weight. -/
def q : ExactGap.Weights := fun s =>
  let n := B.node (B.rank s) 0
  if h : n < 805306368 then ⟨n,h⟩ else ⟨0,by decide⟩

def gauge (s : Contour.State) : ℕ := B.node (B.rank s) 1

/-! ### Free map, graph and copies -/

def free : FreeRound.MapF :=
  ⟨fun j i => field (B.tf.get 0 5 j.val) i.val,fun i => field B.vf i.val,
    fun j i => field (B.wf.get 0 3 j.val) i.val,fun i j => field (B.hf.get 0 5 i.val) j.val,
    fun j => field B.freeSigma j.val,B.bf⟩

def graph : Graph.Binding.Tables := Graph.Binding.KeyPack.tables B.joint.store
def masks : Graph.Binding.Mask.Plan := B.joint.plan fun l => B.labels.testBit l

def copyLayout : CopyZ.Layout 20 :=
  let c := B.packing.copy
  ⟨c.h,c.g,c.e,c.beta,fun i => TableCodec.copyH B.copyH B.copyS 10 10 i.val,
    TableCodec.embed B.copyW 0,10,
    ⟨fun j => ⟨10+j.val,by omega⟩,fun i j e => Fin.ext (by have h : 10+i.val = 10+j.val := congrArg Fin.val e; omega)⟩,
    fun _ => c.cap,c.t,c.b,fun j => B.copyC.get 0 4 j.val⟩

/-! ### One tier, for any shape -/

/-- Read the stored output at flat lane number `(s.flat l).val` for lane `l`. -/
def sheet (s : Shape) (t : Bool) : SheetData s :=
  let b := B.tier t
  let f := B.packing.fold
  { pack := planAt f.a s.m b.offsets b.mask b.zero b.root b.groups
    A := fun i c => field (b.A.get 0 8 (colNo i)) (colNo c)
    H := fun i c => field (b.H.get 0 4 i.val) (colNo c)
    Z := fun i c => field (b.Z.get 0 4 i.val) (colNo c)
    a := fun c => field b.sigma (colNo c)
    dual := fun c => field b.eta (colNo c)
    z := f.z
    X := fun z l => TableCodec.field b.fold s.m z.2.val z.1.val (s.m+1+(s.flat l).val)
    word := fun i => checkpoint f.stride f.a b.fold s.m i.val
    t := f.t
    w := f.w
    c := fun r => TableCodec.embed b.up (7*r.val)
    row := fun z =>
      let d := Nat.log2 (s.m*(8*s.k)) + 1
      rowAt f.stride f.t B.phi (fun p => (b.rounded.get (0,0) d p).1)
        (fun p => (b.rounded.get (0,0) d p).2) b.up b.fold s.k s.m z.val
    basis := basisAt B.packing.scales B.phi B.reserve B.major 16796 s.l }

def side (s : Shape) (t : Bool) : SideData s :=
  let b := B.tier t
  let c := B.packing.side
  { r := c.r, g := c.g, a := c.a, h := c.h
    inv := fun i => if h : i.val < s.k then some ⟨i.val,h⟩ else none
    t := c.t, wc := c.wc, cap := fun _ => c.cap
    C := fun r j => b.sideC.get 0 11 (r.val*(8*s.k+1+s.l) + keyNo j)
    u := c.u, b := c.b
    H := fun j => b.sideH.get 0 b.sideDepth (colNo j)
    readT := c.readT, readW := c.readW
    readC := fun r j => b.pool.get 0 5 ((b.ref >>> (5*(r.val*(s.k+s.l) + readNo j))) % 2^5)
    mode := true }

/-! ### Data beside the packet -/

def directory : ContourParts.Directory := ⟨B.stateCount,B.rank,B.read⟩
def mat (t : Bool) : PayTab.Mat := ⟨(B.tier t).weights,(B.tier t).rounded⟩
def constants (t : Bool) : BatchZ.TierK := (B.tier t).constants
def columns : PayShare.Columns := ⟨B.wide,B.thin,B.phiWide,B.phiThin,B.psi⟩

end Bank

/-! ### Laws of the readers, for every bank -/

theorem codeNo_code (i : Fin 23714) : codeNo (PayShard.code i) = i.val :=
  (PayShard.decode i).2

theorem number_pos (w : Contour.Word) : 1 ≤ number w := by
  have h (w : Contour.Word) : ∀ x, 1 ≤ x → 1 ≤ w.foldl (fun x b => 2*x + b.toNat) x := by
    induction w with
    | nil => exact fun _ h => h
    | cons b w ih => exact fun x h => ih (2*x+b.toNat) (by omega)
  exact h w 1 le_rfl

/-- Spellings of at most `f` letters survive the round trip. -/
theorem letters_number (w acc : Contour.Word) (f : ℕ) (h : w.length ≤ f) :
    letters f (number w) acc = w ++ acc := by
  induction w using List.reverseRecOn generalizing f acc with
  | nil => cases f <;> rfl
  | append_singleton w b ih =>
    rw [List.length_append,List.length_singleton] at h
    obtain ⟨f,rfl⟩ : ∃ g, f = g+1 := ⟨f-1,by omega⟩
    have e : number (w ++ [b]) = 2*number w + b.toNat := by
      simp only [number,List.foldl_append,List.foldl_cons,List.foldl_nil]
    have p := number_pos w
    have l : b.toNat ≤ 1 := Bool.toNat_le b
    have d : (2*number w + b.toNat)/2 = number w := by omega
    have r : decide ((2*number w + b.toNat)%2 = 1) = b := by
      cases b
      · exact decide_eq_false (by simp)
      · exact decide_eq_true (by simp)
    rw [e,letters,ite_eq_right (by omega),d,r,ih _ _ (by omega),List.append_assoc]
    rfl

open Contour Sites in
theorem fold_read (w : Contour.Word) (u : Stack) (s : State) (g : Good u) (e : s.val = keep u) :
    (w.foldl step s).val = keep (readWord u w) := by
  induction w generalizing u s with
  | nil => exact e
  | cons b w ih =>
    cases b with
    | false =>
      refine ih (pop u) (step s false) (goodPop g) ?_
      rw [projectClose g.1,← e]
      rfl
    | true =>
      refine ih (push u) (step s true) (goodPush g) ?_
      rw [projectOpen,← e]
      rfl

/-- The decoder recovers every state from its spelling. -/
theorem stateOf_suffix (s : Contour.State) : stateOf (Contour.suffix s.val) = s := by
  apply Subtype.ext
  rw [stateOf,fold_read _ [] _ Sites.goodEmpty rfl,(Sites.decode s.property).1]
  obtain ⟨u,_,_,e⟩ := Sites.represent s.property
  rw [← e,Contour.keep,Contour.keep,List.filter_filter]
  exact List.filter_congr fun _ _ => Bool.and_self _

namespace Bank
variable (B : Bank)

/-- The outputs `X` are the fields that the row tests square, at the consumer's row number. -/
theorem square_reads (s : Shape) (t : Bool) (z : Signed.Reserve 16796) (l : Lane s.r s.k) :
    (B.sheet s t).X z l =
      ((B.sheet s t).row (finProdFinEquiv (z.2,z.1))).square.fields (s.flat l).val := by
  have d : (z.1.val + 8*z.2.val) / 8 = z.2.val := by omega
  have r : (z.1.val + 8*z.2.val) % 8 = z.1.val := by omega
  change _ = TableCodec.field (B.tier t).fold s.m ((z.1.val + 8*z.2.val) / 8)
    ((z.1.val + 8*z.2.val) % 8) (s.m+1+(s.flat l).val)
  rw [d,r]
  rfl

/-- A state is found again as soon as its spelling is the stored one. -/
theorem read_rank (s : Contour.State)
    (h : B.stateWord.get 0 15 (B.rank s) = number (Contour.suffix s.val)) :
    B.read (B.rank s) = s := by
  have l := (Sites.decode s.property).2
  rw [read,h,letters_number _ _ _ (by omega),List.append_nil,stateOf_suffix]

/-- The directory test of one state on numerals only. -/
theorem hit_words (s : Contour.State) (lt : B.rank s < B.stateCount)
    (h : B.stateWord.get 0 15 (B.rank s) = number (Contour.suffix s.val)) :
    ContourParts.hit B.directory s = true :=
  decide_eq_true ⟨lt,B.read_rank s h⟩

end Bank
end Base
