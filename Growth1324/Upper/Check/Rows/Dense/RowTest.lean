import Growth1324.Upper.Check.Rows.Dense.StoreTest

/-! One used row of either tier over raw words, with every size a parameter. Core Lean only.

`before` is the first half of the dense test: ranges, norm and the eight reads. The second half
is the store test, twice: `signed` sums signed terms, and `packed` reads the same sums out of a
few integer products. The packing is that of `P9Leaf`, with its numerals replaced by the
fields of `Size`. The loops, `Slot`, `Row` and `Lanes` are reused from there.

A coarse row is a row with 80 columns and ten pinned fields, not a padded fine row. The rank of
the square is `Tier.m`, so the tiers may have different ranks. -/
namespace RowLeaf
open P9Leaf (force sumZ each horner nth sumFrom addFrom eachFrom listed field fld used comb count
  below Slot Row Lanes)

/-- Shape and field widths of one tier. A slot has `k` columns, so a row has `8 k`. Fields
`j` with `0 < j`, `w ≤ j` and `j < 20` are pinned to zero. The unit of an output is `2^(r+1)`. -/
structure Size where
  k : Nat
  w : Nat
  l : Nat
  off : Nat
  r : Nat
  wx : Nat
  wb : Nat
  wo : Nat
  wa : Nat
  wc : Nat
  wr : Nat
deriving DecidableEq

/-- What a row reads from its tier. No row enters. -/
structure Tier where
  z : Size
  t : Nat
  cap : Nat
  cx : Nat → Nat
  cg : Nat
  cb : Nat → Nat
  u : Nat
  h : Nat
  m : Nat
  e : Nat
  a : Nat → Int
  H : Nat → Int
  sh : Nat
  tv : Nat
  cv : Nat
  Vx : Nat → Nat → Int
  Vb : Nat → Nat → Int
  A : Nat → Nat → Nat
  c : Nat → Nat
  R : Nat → Nat → Nat

/-- Readers of the row words. `label` serves fine readers and `tag` coarse ones. `width` is the
policy width of each tier. -/
structure Rows where
  x : Nat → Nat
  g : Nat → Int
  b : Nat → Nat
  row : Nat → Nat
  use : Nat → Nat
  up : Nat → Bool
  out : Nat → Nat
  copy : Nat → Nat
  label : Nat → Nat
  tag : Nat → Nat
  width : Bool → Nat

noncomputable section

def forceZ {α : Type} (z : Int) (f : Int → α) : α :=
  Int.rec (motive := fun _ => α) (fun n => force n fun n => f (Int.ofNat n))
    (fun n => force n fun n => f (Int.negSucc n)) z

def within (z : Int) (c : Nat) : Bool := Nat.ble (Int.natAbs z) c
def nonneg (z : Int) : Bool := Nat.beq (Int.toNat (Int.neg z)) 0
def isZero (z : Int) : Bool := Nat.beq (Int.natAbs z) 0
def cols (z : Size) : Nat := Nat.mul 8 z.k

/-! ### Ranges and norm -/

def ranges (T : Tier) (x : Nat) (g : Int) (b : Nat) : Bool :=
  and (each (fun c => within (fld T.z.wx x c) (T.cx c)) (cols T.z))
    (and (within g T.cg) (each (fun l => within (fld T.z.wb b l) (T.cb l)) T.z.l))

/-- Multiply the difference from the preceding slot by T.a c, using zero as the predecessor in slot 0. -/
def slopeAt (T : Tier) (x c : Nat) : Int :=
  Int.mul (T.a c) (Int.sub (fld T.z.wx x c)
    (cond (Nat.blt c T.z.k) (Int.ofNat 0) (fld T.z.wx x (Nat.sub c T.z.k))))

def square (z : Int) : Int := Int.mul z z

def allow (T : Tier) (x : Nat) (g : Int) : Int :=
  Int.sub (square (Int.mul g (Int.ofNat (Nat.pow 2 T.e))))
    (sumZ (fun c => square (slopeAt T x c)) (cols T.z))

def bowl (T : Tier) (x : Nat) : Int :=
  sumZ (fun c => Int.mul (fld T.z.wx x c) (T.H c)) (cols T.z)

/-- The square test at scale `u` and rank `m`. Its four constants are computed from the two. -/
def ballAt (u m : Nat) (y q : Int) : Bool :=
  force (Nat.pow 2 (Nat.mul (Nat.succ u) (Nat.pred (Nat.mul 2 m)))) fun shift =>
  force (Nat.mul (Nat.pow 2 u) shift) fun mask =>
  force (Nat.mul (Nat.pow 2 u)
    (Nat.div (Nat.pred (Nat.pow 2 (Nat.mul (Nat.succ u) (Nat.pred (Nat.mul 4 m)))))
      (Nat.pred (Nat.pow 2 (Nat.succ u))))) fun bias =>
  Nat.beq (Nat.land (Int.toNat (Int.add
      (Int.sub (Int.mul (Int.ofNat shift) (Int.mul (Int.ofNat 2) q)) (Int.mul y y))
      (Int.ofNat bias))) mask) mask

/-- The room under which the square test decides, then the test. -/
def ball (T : Tier) (y q : Int) : Bool :=
  and (and (Nat.blt (Nat.mul (Nat.mul 3 T.m) (Nat.mul T.h T.h)) (Nat.pow 2 T.u))
      (Nat.blt (Nat.add (Nat.mul 2 (Int.natAbs q))
        (Nat.mul (Nat.mul 2 T.m) (Nat.mul T.h T.h))) (Nat.pow 2 T.u)))
    (ballAt T.u T.m y q)

def norm (T : Tier) (x : Nat) (g : Int) (b : Nat) : Bool :=
  and (and (nonneg g) (each (fun l => nonneg (fld T.z.wb b l)) T.z.l))
    (forceZ (allow T x g) fun q => forceZ (bowl T x) fun y => ball T y q)

/-! ### Reads -/

/-- Field `s` of the graph word. It is the signed code plus 6918. -/
def code (w s : Nat) : Nat := field 22 w s

/-- The tier of the row that field value `f > 6918` points to. -/
def goal (R : Rows) (f : Nat) : Bool := R.up (Nat.div (Nat.sub f 6919) 8)

/-- The stored word behind a field value other than 6918. Below it are labels. Above it the
address `8*row+slot` is `f-6919`. A coarse reader of a fine row takes the copy. -/
def wordAt (R : Rows) (coarse : Bool) (f : Nat) : Nat :=
  cond (Nat.blt f 6918) (cond coarse (R.tag (Nat.sub 6918 f)) (R.label (Nat.sub 6918 f)))
    (cond (and coarse (Bool.not (goal R f))) (R.copy (Nat.sub f 6919)) (R.out (Nat.sub f 6919)))

def unit (j : Nat) : Int := cond (Nat.beq j 0) (Int.ofNat (Nat.pow 2 40)) (Int.ofNat 0)

def widthAt (R : Rows) (coarse : Bool) (f : Nat) : Nat :=
  R.width (or coarse (and (Nat.blt 6918 f) (goal R f)))

def wordZ (tv : Nat) (v : Nat → Int) : Int :=
  sumZ (fun j => Int.mul (Int.ofNat (Nat.pow 2 (Nat.mul (Nat.succ tv) j))) (v j)) 26

/-- Padding, range and the packed equation of read `s`. -/
def readAt (T : Tier) (x b s n : Nat) (v : Nat → Int) : Bool :=
  and (each (fun j => or (Nat.blt j n) (or (Nat.ble 20 j) (isZero (v j)))) 26)
    (and (each (fun j => within (v j) T.cv) 26)
      (isZero (Int.sub
        (Int.add
          (sumZ (fun j => Int.mul (fld T.z.wx x (Nat.add (Nat.mul s T.z.k) j)) (T.Vx s j)) T.z.k)
          (sumZ (fun l => Int.mul (fld T.z.wb b l) (T.Vb s l)) T.z.l))
        (Int.mul (Int.ofNat (Nat.pow 2 T.sh)) (wordZ T.tv v)))))

/-- Read `s` of field value `f`. A stored word must be present, that is, not zero. -/
def readOne (T : Tier) (R : Rows) (coarse : Bool) (x b s f : Nat) : Bool :=
  cond (Nat.beq f 6918) (readAt T x b s (widthAt R coarse f) unit)
    (force (wordAt R coarse f) fun w =>
      and (Nat.blt 0 w) (readAt T x b s (widthAt R coarse f) (fun j => fld T.z.wo w j)))

/-- The first half of the test of row `i` with graph word `w`. -/
def before (T : Tier) (R : Rows) (i w : Nat) : Bool :=
  force (R.x i) fun x => forceZ (R.g i) fun g => force (R.b i) fun b => force w fun w =>
    and (and (ranges T x g b) (norm T x g b))
      (each (fun s => force (code w s) fun f => readOne T R (R.up i) x b s f) 8)

/-! ### The remainder, common to both arms of the store test -/

/-- Fields that must be exactly zero. -/
def pinned (z : Size) (j : Nat) : Bool :=
  and (Nat.blt 0 j) (and (Nat.ble z.w j) (Nat.blt j 20))

/-- Ceiling with offset `off` in field 0, nearest below `w`, exact to 19, then ceiling. -/
def lo (z : Size) (j : Nat) : Nat :=
  cond (Nat.beq j 0) (Nat.pred (Nat.mul (Nat.succ z.off) (Nat.pow 2 (Nat.succ z.r))))
    (cond (Nat.blt j z.w) (Nat.pow 2 z.r)
      (cond (Nat.blt j 20) 0 (Nat.pred (Nat.pow 2 (Nat.succ z.r)))))

/-- Check the output bound, zero on pinned fields and the masked rounding residual for n. -/
def rest (z : Size) (t cap out j : Nat) (n : Int) : Bool :=
  and (within (fld z.wo out j) cap)
    (and (or (Bool.not (pinned z j)) (isZero (fld z.wo out j)))
      (Nat.beq (Nat.land
          (Int.toNat (Int.add
            (Int.sub n (Int.mul (fld z.wo out j) (Int.ofNat (Nat.pow 2 (Nat.succ z.r)))))
            (Int.ofNat (Nat.add (lo z j) (Nat.pow 2 t)))))
          (Nat.sub (Nat.pow 2 (Nat.succ t)) (cond (pinned z j) 1 (Nat.pow 2 (Nat.succ z.r)))))
        (Nat.pow 2 t)))

/-! ### Term by term -/

def prodZ (z : Size) (x : Nat) (g : Int) (b : Nat) (s : Slot) (j : Nat) : Int :=
  Int.add
    (cond (Nat.blt j z.k)
      (force (nth s.a j) fun a =>
        sumZ (fun c => Int.mul (fld z.wx x c) (fld z.wa a c)) (cols z))
      (Int.ofNat 0))
    (Int.add (Int.mul g (fld z.wc s.c j))
      (sumFrom (fun l r => Int.mul (fld z.wb b l) (fld z.wr r j)) s.r 0))

def signed (z : Size) (w : Row) : Bool :=
  force w.x fun x => force w.b fun b =>
  eachFrom (fun s y =>
    cond (used w.use s) (each (fun j => rest z w.t w.wc y.out j (prodZ z x w.g b y j)) 26) true)
    w.slots 0

/-! ### Packed -/

/-- The widths under which nothing carries. Closed, and checked once per tier. -/
def fitsLanes (z : Size) (v : Lanes) : Bool :=
  and (and (Nat.ble 1 v.p) (Nat.ble 1 v.m)) (and (Nat.ble (cols z) (Nat.mul v.p v.m))
    (and (Nat.blt (Nat.mul (Nat.mul v.p v.m) (Nat.pow 2 (Nat.add z.wa z.wx)))
        (Nat.pred (Nat.pow 2 (Nat.mul z.wa v.p))))
      (and (Nat.beq (Nat.mul v.q v.h) 26) (and (Nat.ble 1 z.wr)
        (Nat.blt (Nat.mul z.l (Nat.pow 2 (Nat.add z.wb z.wr)))
          (Nat.pow 2 (Nat.mul z.wr v.q)))))))

/-- `P` collects the products and `T` the coefficients. -/
def dotGo (wa M : Nat) (fin : Nat → Nat → Int) (xs : List Nat) : Nat → Nat → Nat → Int :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Int) (fun _ P T => fin P T)
    (fun X _ go a P T => go (Nat.shiftRight a wa) (Nat.add P (Nat.mul X (Nat.land a M)))
      (Nat.add T (Nat.land a M))) xs

/-- Middle lane, then the three offset terms. -/
def middle (z : Size) (n B gu P T : Nat) : Int :=
  Int.subNatNat (Nat.add (Nat.mod (Nat.shiftRight P n) B)
      (Nat.mul (cols z) (Nat.mul (Nat.pow 2 (Nat.pred z.wx)) (Nat.pow 2 (Nat.pred z.wa)))))
    (Nat.add (Nat.mul (Nat.pow 2 (Nat.pred z.wx)) (Nat.mod T (Nat.pred B))) gu)

/-- One inner product over the `8 k` columns. -/
def dotA (z : Size) (n B M gu : Nat) (xs : List Nat) (a : Nat) : Int :=
  dotGo z.wa M (middle z n B gu) xs (Nat.mod a (Nat.pow 2 (Nat.mul z.wa (cols z)))) 0 0

/-- One value of the extra columns, from lane `k` of the two sums. -/
def extra (z : Size) (W P T e gb k : Nat) : Int :=
  Int.subNatNat (Nat.add (field W P k) e)
    (Nat.add (Nat.mul (Nat.pow 2 (Nat.pred z.wb)) (field W T k)) gb)

/-- The fields `j`, `q+j`, `2q+j`, ... of the extra columns, weighted and unweighted. -/
def heavy (z : Size) (N b j : Nat) (rs : List Nat) : Nat :=
  addFrom (fun l r => Nat.mul (field z.wb b l)
    (Nat.land (Nat.shiftRight r (Nat.mul z.wr j)) N)) rs 0
def light (z : Size) (N j : Nat) (rs : List Nat) : Nat :=
  addFrom (fun _ r => Nat.land (Nat.shiftRight r (Nat.mul z.wr j)) N) rs 0

def slotP (z : Size) (v : Lanes) (n B M N W gu : Nat) (xs : List Nat) (g : Int) (b t cap : Nat)
    (y : Slot) : Bool :=
  force (addFrom (fun _ _ => Nat.mul (Nat.pow 2 (Nat.pred z.wb)) (Nat.pow 2 (Nat.pred z.wr)))
    y.r 0) fun e =>
  force (Nat.mul (Nat.pow 2 (Nat.pred z.wr)) (addFrom (fun l _ => field z.wb b l) y.r 0)) fun gb =>
  each (fun j =>
    force (heavy z N b j y.r) fun P => force (light z N j y.r) fun T =>
    each (fun k => force (Nat.add (Nat.mul v.q k) j) fun i =>
      rest z t cap y.out i
        (Int.add (cond (Nat.blt i z.k) (dotA z n B M gu xs (nth y.a i)) (Int.ofNat 0))
          (Int.add (Int.mul g (fld z.wc y.c i)) (extra z W P T e gb k)))) v.h) v.q

def packed (z : Size) (v : Lanes) (w : Row) : Bool :=
  force (Nat.pow 2 (Nat.mul z.wa v.p)) fun B =>
  force (comb z.wa (Nat.mul z.wa v.p) v.m) fun M =>
  force (comb z.wr (Nat.mul z.wr v.q) v.h) fun N =>
  force (Nat.mul (Nat.mul z.wa v.p) (Nat.pred v.m)) fun n =>
  force (Nat.mul z.wr v.q) fun W =>
  force w.b fun b =>
  force (Nat.mod w.x (Nat.pow 2 (Nat.mul z.wx (cols z)))) fun x =>
  listed (fun r => horner B (fun k => field z.wx x (Nat.add (Nat.mul v.p k) r)) v.m)
    (fun xs =>
      force (Nat.mul (Nat.pow 2 (Nat.pred z.wa))
        (Nat.mod (addFrom (fun _ X => X) xs 0) (Nat.pred B))) fun gu =>
      eachFrom (fun s y =>
        cond (used w.use s) (slotP z v n B M N W gu xs w.g b w.t w.wc y) true) w.slots 0) v.p

/-! ### Presence and extent of the raw words -/

/-- Every list has its full length and no word has a bit beyond its last field. -/
def fitsSlot (z : Size) (y : Slot) : Bool :=
  and (Nat.beq (count y.a) z.k) (and (Nat.beq (count y.r) z.l)
    (and (below (Nat.pow 2 (Nat.mul z.wa (cols z))) y.a)
      (and (below (Nat.pow 2 (Nat.mul z.wr 26)) y.r)
        (and (Nat.blt y.c (Nat.pow 2 (Nat.mul z.wc 26)))
          (Nat.blt y.out (Nat.pow 2 (Nat.mul z.wo 26)))))))

/-- The last clause puts word 0 outside the output cap for the later used-slot test. Every field of 0 is
`-2^(wo-1)`, which is then out of range. -/
def fitsRow (z : Size) (w : Row) : Bool :=
  and (Nat.blt w.x (Nat.pow 2 (Nat.mul z.wx (cols z))))
    (and (Nat.blt w.b (Nat.pow 2 (Nat.mul z.wb z.l)))
      (and (Nat.blt w.use 256) (and (Nat.ble 1 w.use)
        (and (Nat.beq (List.rec (motive := fun _ => Nat) 0 (fun _ _ n => Nat.succ n) w.slots) 8)
          (and (eachFrom (fun _ y => fitsSlot z y) w.slots 0)
            (Nat.blt w.wc (Nat.pow 2 (Nat.pred z.wo))))))))

/-- What a leaf evaluates for the stores: widths, presence, extent, then the row. -/
def leaf (z : Size) (v : Lanes) (w : Row) : Bool :=
  and (fitsLanes z v) (and (fitsRow z w) (packed z v w))

/-! ### The raw words of one row -/

def slotOf (T : Tier) (R : Rows) (i s : Nat) : Slot :=
  ⟨(List.range T.z.k).map (T.A s),T.c s,(List.range T.z.l).map (T.R s),
    R.out (Nat.add (Nat.mul 8 i) s)⟩

def rowOf (T : Tier) (R : Rows) (i : Nat) : Row :=
  ⟨R.x i,R.g i,R.b i,R.use i,T.t,T.cap,(List.range 8).map (slotOf T R i)⟩

/-- One used row of either tier, term by term. -/
def row (T : Bool → Tier) (R : Rows) (i : Nat) : Bool :=
  and (before (T (R.up i)) R i (R.row i)) (signed (T (R.up i)).z (rowOf (T (R.up i)) R i))

/-- The coarse shape: 10 columns a slot, fields 10 to 19 pinned, offset 5. -/
def coarseSize : Size := ⟨10,10,48,5,59,72,56,56,48,48,64⟩
/-- The fine shape: 20 columns a slot, no pinned field, offset 3. -/
def fineSize : Size := ⟨20,20,48,3,59,72,56,56,48,48,64⟩
/-- Three words of 27 lanes and two of 13. With coarseSize the lane widths are 144 and 128 bits. -/
def coarseLanes : Lanes := ⟨3,27,2,13⟩
/-- Three words of 54 lanes and two of 13. With fineSize the lane widths are 144 and 128 bits. -/
def fineLanes : Lanes := ⟨3,54,2,13⟩

theorem coarse_fits : fitsLanes coarseSize coarseLanes = true := by decide +kernel
theorem fine_fits : fitsLanes fineSize fineLanes = true := by decide +kernel

end
end RowLeaf
