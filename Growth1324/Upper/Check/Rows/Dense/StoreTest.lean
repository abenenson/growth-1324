import Init

/-! The store test of one fine dense row, twice: `signed` sums signed terms one by one, and
`packed` reads the same sums out of a few integer products. Core Lean only. Nothing here is a proof
about the two; that is `Growth1324.Upper.Check.Rows.Dense.PackedStoreTest`, which no leaf imports.

Both arms read the same raw words and share one remainder `rest`. No packed literal is
supplied: every packed word is a function of a raw word.

* A coefficient word has 160 fields of 48 bits. Every `p`-th field, cut out by one mask, is a
  word with lanes of `48 p` bits, so the table needs no second copy.
* An input word has 160 fields of 72 bits. It is written once per row into `p` words of such
  lanes, last field first. The middle lane of the sum of the `p` products is then the inner
  product, if no lower lane carries. `Lanes.ok` is the explicit width check for that.
* The extra columns are scalars times words, so one sum of products holds `h` fields at once.

Recursors are named directly, so that a step costs the kernel one recursor rule. -/
namespace P9Leaf

/-- The raw words of one slot: 20 coefficient words, the constant column, 48 extra columns
and the stored output. -/
structure Slot where
  a : List Nat
  c : Nat
  r : List Nat
  out : Nat
deriving DecidableEq

/-- The raw words of one row, and two constants of its tier. -/
structure Row where
  x : Nat
  g : Int
  b : Nat
  use : Nat
  t : Nat
  wc : Nat
  slots : List Slot
deriving DecidableEq

noncomputable section

/-! ### Evaluation -/

/-- Reduces `k` to a numeral once and hands the numeral on. -/
def force {α : Type} (k : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) k

def sumZ (f : Nat → Int) (n : Nat) : Int :=
  Nat.rec (motive := fun _ => Int) (Int.ofNat 0) (fun i s => Int.add s (f i)) n

def each (p : Nat → Bool) (n : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i s => and (p i) s) n

/-- `g 0` in the highest lane, `g (n-1)` in the lowest. -/
def horner (B : Nat) (g : Nat → Nat) (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun k y => Nat.add (Nat.mul y B) (g k)) n

def nth (xs : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun a _ f i => Nat.rec (motive := fun _ => Nat) a (fun j _ => f j) i) xs

def sumFrom (f : Nat → Nat → Int) (xs : List Nat) : Nat → Int :=
  List.rec (motive := fun _ => Nat → Int) (fun _ => Int.ofNat 0)
    (fun a _ s i => Int.add (f i a) (s (Nat.succ i))) xs

def addFrom (f : Nat → Nat → Nat) (xs : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun a _ s i => Nat.add (f i a) (s (Nat.succ i))) xs

def eachFrom (p : Nat → Slot → Bool) (xs : List Slot) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun a _ s i => and (p i a) (s (Nat.succ i))) xs

def listGo {α : Type} (f : Nat → Nat) (k : List Nat → α) (p : Nat) : List Nat → α :=
  Nat.rec (motive := fun _ => List Nat → α) k
    (fun r go xs => force (f r) fun y => go (List.cons y xs)) p

/-- `k [f 0, ..., f (p-1)]` with every entry reduced first. -/
def listed {α : Type} (f : Nat → Nat) (k : List Nat → α) (p : Nat) : α := listGo f k p List.nil

/-! ### Fields -/

/-- Field `i` of width `w`. -/
def field (w x i : Nat) : Nat := Nat.mod (Nat.shiftRight x (Nat.mul w i)) (Nat.pow 2 w)

/-- The signed value of a field stored with offset `2^(w-1)`. -/
def fld (w x i : Nat) : Int := Int.subNatNat (field w x i) (Nat.pow 2 (Nat.pred w))

def used (u s : Nat) : Bool := Nat.beq (Nat.mod (Nat.shiftRight u s) 2) 1

/-! ### The remainder, common to both arms -/

/-- The rounding offset of the fine tier: ceiling with offset 3, nearest, ceiling. -/
def lo (i : Nat) : Nat :=
  cond (Nat.beq i 0) (Nat.pred (Nat.mul 4 (Nat.pow 2 60)))
    (cond (Nat.blt i 20) (Nat.pow 2 59) (Nat.pred (Nat.pow 2 60)))

/-- Check the output bound and the masked rounding residual for the product n. -/
def rest (t wc out i : Nat) (n : Int) : Bool :=
  and (Nat.ble (Int.natAbs (fld 56 out i)) wc)
    (Nat.beq
      (Nat.land
        (Int.toNat (Int.add (Int.sub n (Int.mul (fld 56 out i) (Int.ofNat (Nat.pow 2 60))))
          (Int.ofNat (Nat.add (lo i) (Nat.pow 2 t)))))
        (Nat.sub (Nat.pow 2 (Nat.succ t)) (Nat.pow 2 60)))
      (Nat.pow 2 t))

/-! ### Term by term -/

def prodZ (x : Nat) (g : Int) (b : Nat) (z : Slot) (i : Nat) : Int :=
  Int.add
    (cond (Nat.blt i 20)
      (force (nth z.a i) fun a => sumZ (fun c => Int.mul (fld 72 x c) (fld 48 a c)) 160)
      (Int.ofNat 0))
    (Int.add (Int.mul g (fld 48 z.c i))
      (sumFrom (fun l r => Int.mul (fld 56 b l) (fld 64 r i)) z.r 0))

def signed (w : Row) : Bool :=
  force w.x fun x => force w.b fun b =>
  eachFrom (fun s z =>
    cond (used w.use s) (each (fun i => rest w.t w.wc z.out i (prodZ x w.g b z i)) 26) true)
    w.slots 0

/-! ### Packed -/

/-- `p` words of `m` lanes for the inputs, `q` words of `h` lanes for the extra columns. -/
structure Lanes where
  p : Nat
  m : Nat
  q : Nat
  h : Nat

/-- The widths under which nothing carries. Closed, and checked once. -/
def Lanes.ok (v : Lanes) : Bool :=
  and (Nat.ble 1 v.p) (and (Nat.ble 160 (Nat.mul v.p v.m))
    (and (Nat.blt (Nat.mul (Nat.mul v.p v.m) (Nat.pow 2 120))
        (Nat.pred (Nat.pow 2 (Nat.mul 48 v.p))))
      (and (Nat.beq (Nat.mul v.q v.h) 26)
        (Nat.blt (Nat.mul 48 (Nat.pow 2 120)) (Nat.pow 2 (Nat.mul 64 v.q))))))

/-- `w` ones at the foot of each of `m` lanes of `S` bits. -/
def comb (w S m : Nat) : Nat :=
  Nat.mul (Nat.pred (Nat.pow 2 w))
    (Nat.div (Nat.pred (Nat.pow 2 (Nat.mul S m))) (Nat.pred (Nat.pow 2 S)))

/-- `P` collects the products and `T` the coefficients. -/
def dotGo (M : Nat) (fin : Nat → Nat → Int) (xs : List Nat) : Nat → Nat → Nat → Int :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Int) (fun _ P T => fin P T)
    (fun X _ go a P T => go (Nat.shiftRight a 48) (Nat.add P (Nat.mul X (Nat.land a M)))
      (Nat.add T (Nat.land a M))) xs

/-- Middle lane, then the three offset terms. `gu` is `2^47` times the sum of the inputs. The
sum of the lanes of `T` is `T` modulo `B-1`. -/
def middle (n B gu P T : Nat) : Int :=
  Int.subNatNat (Nat.add (Nat.mod (Nat.shiftRight P n) B) (Nat.mul 160 (Nat.pow 2 118)))
    (Nat.add (Nat.mul (Nat.pow 2 71) (Nat.mod T (Nat.pred B))) gu)

/-- One inner product over 160 columns. -/
def dotA (n B M gu : Nat) (xs : List Nat) (a : Nat) : Int :=
  dotGo M (middle n B gu) xs (Nat.mod a (Nat.pow 2 7680)) 0 0

/-- One value of the extra columns, from lane `k` of the two sums. -/
def extra (W P T e gb k : Nat) : Int :=
  Int.subNatNat (Nat.add (field W P k) e) (Nat.add (Nat.mul (Nat.pow 2 55) (field W T k)) gb)

/-- The fields `j`, `q+j`, `2q+j`, ... of the extra columns, weighted and unweighted. -/
def heavy (N b j : Nat) (rs : List Nat) : Nat :=
  addFrom (fun l r => Nat.mul (field 56 b l) (Nat.land (Nat.shiftRight r (Nat.mul 64 j)) N)) rs 0
def light (N j : Nat) (rs : List Nat) : Nat :=
  addFrom (fun _ r => Nat.land (Nat.shiftRight r (Nat.mul 64 j)) N) rs 0

def slotP (v : Lanes) (n B M N W gu : Nat) (xs : List Nat) (g : Int) (b t wc : Nat) (z : Slot) :
    Bool :=
  force (addFrom (fun _ _ => Nat.pow 2 118) z.r 0) fun e =>
  force (Nat.mul (Nat.pow 2 63) (addFrom (fun l _ => field 56 b l) z.r 0)) fun gb =>
  each (fun j =>
    force (heavy N b j z.r) fun P => force (light N j z.r) fun T =>
    each (fun k => force (Nat.add (Nat.mul v.q k) j) fun i =>
      rest t wc z.out i
        (Int.add (cond (Nat.blt i 20) (dotA n B M gu xs (nth z.a i)) (Int.ofNat 0))
          (Int.add (Int.mul g (fld 48 z.c i)) (extra W P T e gb k)))) v.h) v.q

def packed (v : Lanes) (w : Row) : Bool :=
  force (Nat.pow 2 (Nat.mul 48 v.p)) fun B =>
  force (comb 48 (Nat.mul 48 v.p) v.m) fun M =>
  force (comb 64 (Nat.mul 64 v.q) v.h) fun N =>
  force (Nat.mul (Nat.mul 48 v.p) (Nat.pred v.m)) fun n =>
  force (Nat.mul 64 v.q) fun W =>
  force w.b fun b =>
  force (Nat.mod w.x (Nat.pow 2 11520)) fun x =>
  listed (fun r => horner B (fun k => field 72 x (Nat.add (Nat.mul v.p k) r)) v.m)
    (fun xs =>
      force (Nat.mul (Nat.pow 2 47) (Nat.mod (addFrom (fun _ X => X) xs 0) (Nat.pred B))) fun gu =>
      eachFrom (fun s z =>
        cond (used w.use s) (slotP v n B M N W gu xs w.g b w.t w.wc z) true) w.slots 0) v.p

/-! ### Presence and extent of the raw words -/

def below (n : Nat) (xs : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun a _ s => and (Nat.blt a n) s) xs

def count (xs : List Nat) : Nat := addFrom (fun _ _ => 1) xs 0

/-- Every list has its full length and no word has a bit beyond its last field. The signed
arm ignores such bits, so this is a refusal on top of the test, not a part of it. -/
def Slot.fits (z : Slot) : Bool :=
  and (Nat.beq (count z.a) 20) (and (Nat.beq (count z.r) 48)
    (and (below (Nat.pow 2 7680) z.a) (and (below (Nat.pow 2 1664) z.r)
      (and (Nat.blt z.c (Nat.pow 2 1248)) (Nat.blt z.out (Nat.pow 2 1456))))))

def Row.fits (w : Row) : Bool :=
  and (Nat.blt w.x (Nat.pow 2 11520)) (and (Nat.blt w.b (Nat.pow 2 2688))
    (and (Nat.blt w.use 256) (and (Nat.ble 1 w.use)
      (and (Nat.beq (List.rec (motive := fun _ => Nat) 0 (fun _ _ n => Nat.succ n) w.slots) 8)
        (eachFrom (fun _ z => z.fits) w.slots 0)))))

/-- What a leaf evaluates: widths, presence, extent, then the row. -/
def leaf (v : Lanes) (w : Row) : Bool := and v.ok (and w.fits (packed v w))

/-- Three words of 54 lanes of 144 bits, and two words of 13 lanes of 128 bits. -/
def wide : Lanes := ⟨3,54,2,13⟩

end
end P9Leaf
