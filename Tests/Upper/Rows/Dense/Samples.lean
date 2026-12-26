import Growth1324.Upper.Check.Rows.Dense.RowTest

/-! Two synthetic rows for the controls: row 4 is coarse with rank 12, row 5 fine with rank 14.

All numbers are small integer formulas made up here. Nothing is taken from a table of the
certificate. The integers come first (`val`, `coef`, `value`), and `enc` turns them into raw words.
The stored outputs are rounded from `value`, a sum over the integers, not from the words. So an
accepted row checks the resulting rounded fields against the packed computation. -/
namespace RowLeaf.Controls

noncomputable section

/-- `n` fields of `s` bits with bias `2^(s-1)`, field 0 lowest. -/
def enc (s n : Nat) (f : Nat → Int) : Nat :=
  (List.range n).foldr (fun i w =>
    Nat.add (Nat.mul w (Nat.pow 2 s)) (Int.toNat (Int.add (f i) (Int.ofNat (Nat.pow 2 (s-1)))))) 0

/-- A power of two as one kernel numeral. -/
def two (n : Nat) : Int := Int.ofNat (Nat.pow 2 n)

def sum (n : Nat) (f : Nat → Int) : Int := (List.range n).foldr (fun i t => Int.add (f i) t) 0

/-! ### Integers -/

/-! The formulas are written with core functions, which the kernel evaluates without unfolding an
instance at every step. -/

/-- `a x + b y + c z + d`. -/
def lin (a x b y c z d : Nat) : Nat :=
  Nat.add (Nat.add (Nat.mul a x) (Nat.mul b y)) (Nat.add (Nat.mul c z) d)

/-- `(a % m - k) * 2^e + p - q`. -/
def mix (m k e a p q : Nat) : Int :=
  Int.subNatNat (Nat.add (Nat.mul (Nat.mod a m) (Nat.pow 2 e)) p)
    (Nat.add (Nat.mul k (Nat.pow 2 e)) q)

/-- Read `s` of either row, at a field below the width of the read. -/
def val (s j : Nat) : Int := mix 101 50 30 (lin 37 s 11 j 0 0 5) s j

def beta (l : Nat) : Int := mix 23 0 25 (lin 29 l 0 0 0 0 3) 0 0

/-- The vector behind read `s` at width `n`. Read 7 is the unit. -/
def read (n s i : Nat) : Int :=
  cond (Nat.beq s 7) (cond (Nat.beq i 0) (two 40) (Int.ofNat 0))
    (cond (Nat.blt i n) (val s i) (cond (Nat.blt i 20) (Int.ofNat 0)
      (Int.mul (Int.ofNat (Nat.sub 7 s)) (beta (Nat.sub i 20)))))

/-- Reads 2 and 5 point to a coarse row, so they are narrow for both readers. -/
def wide (coarse : Bool) (s : Nat) : Nat :=
  cond (or coarse (or (Nat.beq s 2) (Nat.beq s 5))) 10 20

def cols (coarse : Bool) : Nat := cond coarse 10 20
def input (coarse : Bool) (c : Nat) : Int :=
  read (wide coarse (Nat.div c (cols coarse))) (Nat.div c (cols coarse)) (Nat.mod c (cols coarse))

def coef (s j c : Nat) : Int := mix 31 15 40 (lin 13 s 7 j 17 c 1) c j

/-- Zero in the pinned fields of a coarse output. -/
def free (coarse : Bool) (i : Nat) (v : Int) : Int :=
  cond (and coarse (and (Nat.ble 10 i) (Nat.blt i 20))) (Int.ofNat 0) v
def coefG (coarse : Bool) (s i : Nat) : Int :=
  free coarse i (mix 17 8 43 (lin 5 s 3 i 0 0 2) i 0)
def coefB (coarse : Bool) (s l i : Nat) : Int :=
  free coarse i (mix 29 14 55 (lin 11 s 5 l 3 i 0) l i)

/-- The least value that the norm test accepts. -/
def scale (coarse : Bool) : Int := cond coarse 1590 1773

def value (coarse : Bool) (s i : Nat) : Int :=
  Int.add (cond (Nat.blt i (cols coarse))
      (sum (Nat.mul 8 (cols coarse)) fun c => Int.mul (input coarse c) (coef s i c)) (Int.ofNat 0))
    (Int.add (Int.mul (scale coarse) (coefG coarse s i))
      (sum 48 fun l => Int.mul (beta l) (coefB coarse s l i)))

/-- Ceiling with the offset of the tier, nearest, zero, or ceiling, in units of `2^60`. -/
def output (coarse : Bool) (s i : Nat) : Int :=
  if i = 0 then (value coarse s i + (if coarse then 6 else 4) * two 60 - 1) / two 60
  else if i < cols coarse then (value coarse s i + two 59) / two 60
  else if i < 20 then 0 else (value coarse s i + two 60 - 1) / two 60

/-! ### Tiers -/

/-- Reads: `4` times the column on the field it selects, in digits of 71 bits. -/
def colX (_ j : Nat) : Int := two (2+71*j)
def colB (s l : Nat) : Int := if l < 6 then (7-s : Nat) * two (2+71*(20+l)) else 0

/-- Row `c` of the norm reads column `c` alone, with weight `2^7`, mirrored over `2 m` digits. -/
def spread (m : Nat) (weight : Nat → Int) (c : Nat) : Int :=
  if c < m then weight c * (two (111*c) + two (111*(2*m-1-c))) else 0

def tiers (coarse : Bool) : Tier where
  z := cond coarse coarseSize fineSize
  t := 130
  cap := 2^40
  cx := fun _ => 2^40
  cg := 2^12
  cb := fun _ => 2^30
  u := 110
  h := 2^48
  m := cond coarse 12 14
  e := 33
  a := fun c => (c % 3 : Nat) + 1
  H := spread (cond coarse 12 14) fun _ => two 7
  sh := 2
  tv := 70
  cv := 2^41
  Vx := colX
  Vb := colB
  A := fun s j => enc 48 (8 * cols coarse) (coef s j)
  c := fun s => enc 48 26 (coefG coarse s)
  R := fun s l => enc 64 26 (coefB coarse s l)

/-! ### Rows -/

/-- Even rows are coarse. -/
def up (i : Nat) : Bool := Nat.beq (i % 2) 0

/-- Read 0 is label 1, read 1 is slot 1 of row 3, read 2 is slot 2 of row 2, read 3 is label 2,
read 4 is slot 4 of row 3, read 5 is slot 5 of row 2, read 6 is label 3, read 7 is the unit. -/
def codes : List Nat := [6917,6944,6937,6916,6947,6940,6915,6918]
def graph : Nat := codes.foldr (fun f w => Nat.add (Nat.mul w (2^22)) f) 0

def rows : Rows where
  x := fun i => enc 72 (8 * cols (up i)) (input (up i))
  g := fun i => scale (up i)
  b := fun _ => enc 56 48 beta
  row := fun _ => graph
  use := fun _ => 255
  up := up
  out := fun a =>
    if a < 24 then enc 56 26 (read 10 (a % 8))
    else if a < 32 then enc 56 26 (read 20 (a % 8))
    else enc 56 26 (output (up (a / 8)) (a % 8))
  copy := fun a => enc 56 26 (read 10 (a % 8))
  label := fun l => enc 56 26 (read 20 (3*(l-1)))
  tag := fun l => enc 56 26 (read 10 (3*(l-1)))
  width := cols

/-- The two raw rows as the leaves see them. -/
def coarse : P9Leaf.Row := rowOf (tiers true) rows 4
def fine : P9Leaf.Row := rowOf (tiers false) rows 5

/-! ### Changed data -/

/-- The first half of a row under a changed tier or changed readers. -/
def first (T : Tier) (R : Rows) (i : Nat) : Bool := before T R i (R.row i)
/-- The norm of a row. -/
def normOf (T : Tier) (R : Rows) (i : Nat) : Bool := norm T (R.x i) (R.g i) (R.b i)
/-- The same row with its first slot replaced. -/
def withSlot (w : P9Leaf.Row) (y : P9Leaf.Slot) : P9Leaf.Row :=
  { w with slots := y :: w.slots.tail }
/-- The extra inputs with the last one negative. -/
def debit (l : Nat) : Int := if l = 47 then -1 else beta l
end
end RowLeaf.Controls
