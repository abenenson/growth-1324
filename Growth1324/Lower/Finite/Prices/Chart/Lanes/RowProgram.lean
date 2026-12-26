module

public import Growth1324.Lower.Finite.Prices.Chart.Lanes.Statements
public import Growth1324.Lower.Finite.Prices.Chart.Tails.Statements

/-! # The test of whole rows, 32 columns at a time

Every word and every vector is a function of a few small numbers: the end `z`, a length, a row and a
position. The kernel keeps the value of each closed call, so a word that several rows or columns read is
made once, and no long literal is bound. All positions are forced before they enter a call.

A word has 64 cells of 192 bits. For the products its even and its odd cells go to two numbers of 32
lanes of 384 bits (`cells`). For the turns the words of the rows on a chain are put side by side, 32
columns with 6144 bits for each row. `column` then takes one cell of each row and moves the cells to
places 272 bits apart by one remainder modulo `2^5872-1`.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Checker.Direct.Chart.Whole.Rowwise
open Domino.Lanes

/-- The lower end for `false` and the upper end for `true`. -/
def side : Bool → Box → Nat
  | false => Box.lo
  | true => Box.hi

/-- `f 0 + … + f (n-1)`. -/
noncomputable def sumTo (n : Nat) (f : Nat → Nat) : Nat :=
  Nat.rec (motive := fun _ ↦ Nat) 0 (fun k s ↦ Nat.add s (f k)) n

/-- Lane `v`, read with a shift. -/
def nth (L x v : Nat) : Nat := Nat.mod (Nat.shiftRight x (Nat.mul L v)) (Nat.pow 2 L)

def lowMask : Nat := lower 192 64 128
def topMask : Nat := upper 192 64 128
def cellMask : Nat := lower 384 32 192
def columnMask : Nat := lower 6144 19 192
def folding : Nat := Nat.sub (Nat.pow 2 5872) 1
def wordTop : Nat := Nat.pow 2 12288

/-! ## Words of ends -/

section
variable (g : Grid) (s : Store) (z : Bool)

def low (u b : Nat) : Nat := Nat.land (s.word u b) lowMask
def high (u b : Nat) : Nat :=
  Nat.add (low s u b) (Nat.shiftRight (Nat.sub (s.word u b) (low s u b)) 128)
def edge (u b : Nat) : Nat := bif z then high s u b else low s u b

/-- Increments of row `u` of length `k`, by the words of its prefix row. -/
def step (k u b : Nat) : Nat :=
  Nat.casesOn (motive := fun _ ↦ Nat) k (edge s z u b) fun n ↦
    atNat ((g.row u).x n) fun p ↦ Nat.sub (edge s z u b) (edge s z p b)

/-- Column zero has its own table. -/
def head (u : Nat) : Nat := side z (box (s.zero u))
def headStep (k u : Nat) : Nat :=
  Nat.casesOn (motive := fun _ ↦ Nat) k (head s z u) fun n ↦
    atNat ((g.row u).x n) fun p ↦ Nat.sub (head s z u) (head s z p)

/-- The number of words that hold `n` columns. -/
def wordCount (n : Nat) : Nat := Nat.div (Nat.add n 63) 64

/-- No bit above the last cell, and upper ends below `2^128`. -/
def wordOk (u b : Nat) : Bool := Nat.blt (s.word u b) wordTop && clear (high s u b) topMask

/-- Test all words covering `n` columns and compare the first cell of word zero with column zero. -/
def lineOk (n u : Nat) : Bool :=
  Nat.beq (Nat.mod (s.word u 0) (Nat.pow 2 192)) (Nat.mod (s.zero u) (Nat.pow 2 192)) &&
    every (wordCount n) (wordOk s u)

/-- Test both ends of word `b` against prefix `n` of row `u`. `chainOk` checks all words. -/
def riseWord (n u b : Nat) : Bool := atNat ((g.row u).x n) fun p ↦
  apart 192 64 128 (edge s false u b) (edge s false p b) &&
    apart 192 64 128 (edge s true u b) (edge s true p b)
def chainOk (n u : Nat) : Bool := every (wordCount g.breadth) (riseWord g s n u)

/-! ## The two products with column zero -/

/-- The cells `2*v+c` of a word, one in each lane of 384 bits. -/
def cells (c w : Nat) : Nat := Nat.land (Nat.shiftRight w (Nat.mul 192 c)) cellMask

/-- The prefix that belongs to tail `k`: an increment, and a total for the last tail that differs. -/
def partner (m w i k b : Nat) : Nat :=
  atNat (Nat.sub m k) fun t ↦ atNat ((g.row i).x t) fun u ↦
    bif Nat.blt k w then step g s z t u b else edge s z u b
def headPartner (m w i k : Nat) : Nat :=
  atNat (Nat.sub m k) fun t ↦ atNat ((g.row i).x t) fun u ↦
    bif Nat.blt k w then headStep g s z t u else head s z u

/-- The products of the prefixes in the columns of a word with the tails in column zero. -/
noncomputable def leftBlock (m w i b c : Nat) : Nat := sumTo (Nat.succ w) fun k ↦
  Nat.mul (cells c (partner g s z m w i k b)) (atNat ((g.row i).y k) (head s z))

/-- The products of the tails in the columns of a word with the prefixes in column zero. -/
noncomputable def rightBlock (m w i b c : Nat) : Nat := sumTo (Nat.succ w) fun k ↦
  Nat.mul (cells c (atNat ((g.row i).y k) fun u ↦ edge s z u b)) (headPartner g s z m w i k)

/-! ## Vectors along the prefixes and along the tails -/

/-- Half a word, 32 columns. -/
def half (e : Nat → Nat) (a : Nat) : Nat :=
  atNat (Nat.div a 2) fun b ↦ nth 6144 (e b) (Nat.mod a 2)

noncomputable def prefixes (k u a : Nat) : Nat :=
  Nat.rec (motive := fun _ ↦ Nat → Nat) (fun u ↦ half (step g s z 0 u) a)
    (fun n f u ↦ Nat.add (atNat ((g.row u).x n) f)
      (Nat.shiftLeft (half (step g s z (Nat.succ n) u) a) (Nat.mul 6144 (Nat.succ n)))) k u

noncomputable def suffixes (k u a : Nat) : Nat :=
  Nat.rec (motive := fun _ ↦ Nat → Nat) (fun u ↦ half (edge s z u) a)
    (fun n f u ↦ Nat.add (atNat ((g.row u).y n) f)
      (Nat.shiftLeft (half (edge s z u) a) (Nat.mul 6144 (Nat.succ n)))) k u

/-- One in the places `w+1, …, m`. -/
noncomputable def repeats (m w : Nat) : Nat := sumTo (Nat.sub m w) fun k ↦
  Nat.shiftLeft 1 (Nat.mul 6144 (Nat.add (Nat.succ w) k))

/-- All tails. The last one stands in all places from `w` to `m`. -/
noncomputable def tails (m w i a : Nat) : Nat := atNat ((g.row i).y w) fun u ↦
  Nat.add (suffixes g s z w u a) (Nat.mul (half (edge s z u) a) (repeats m w))

/-- One column of 32, with its cells moved to places 272 bits apart. -/
def column (e v : Nat) : Nat :=
  Nat.mod (Nat.land (Nat.shiftRight e (Nat.mul 192 v)) columnMask) folding

noncomputable def incs (m i r : Nat) : Nat :=
  atNat (Nat.div r 32) fun a ↦ column (prefixes g s z m i a) (Nat.mod r 32)
noncomputable def sufs (m w i l : Nat) : Nat :=
  atNat (Nat.div l 32) fun a ↦ column (tails g s z m w i a) (Nat.mod l 32)
noncomputable def rises (m w i l : Nat) : Nat :=
  atNat ((g.col l).x 1) fun t ↦ Nat.sub (sufs g s z m w i l) (sufs g s z m w i t)

/-- No total decreases when the first letter of column `l` is added again. -/
noncomputable def riseOk (m w i l : Nat) : Bool :=
  atNat ((g.col l).x 1) fun t ↦ apart 272 19 128 (sufs g s z m w i l) (sufs g s z m w i t)

/-- The products of all turns of column `j`. -/
noncomputable def turned (m w i j : Nat) (l : List Nat) : Nat :=
  List.rec (motive := fun _ ↦ Nat) 0 (fun v _ a ↦ Nat.add a
    (atNat ((g.col j).x v) fun r ↦ atNat ((g.col j).y v) fun l ↦
      Nat.mul (incs g s z m i r) (rises g s z m w i l))) l

/-! ## One sum for each column, from its tail -/

variable (q : Plan)

noncomputable def front (m w i n j : Nat) : Nat :=
  Nat.rec (motive := fun _ ↦ Nat → Nat) (fun _ ↦ 0) (fun _ f j ↦
    Nat.add (Nat.add (atNat (q.tail j) f)
        (atNat (Nat.div j 64) fun b ↦ atNat (Nat.mod j 2) fun c ↦
          nth 384 (leftBlock g s z m w i b c) (Nat.div (Nat.mod j 64) 2)))
      (nth 272 (turned g s z m w i j (q.turns j)) m)) n j

/-- The sums of 32 columns side by side. Places past the last column stay empty. -/
noncomputable def gathered (size : Nat → Nat) (m w i b c : Nat) : Nat := sumTo 32 fun v ↦
  atNat (Nat.add (Nat.add (Nat.mul 64 b) (Nat.mul 2 v)) c) fun j ↦
    bif Nat.blt j g.breadth then
      Nat.shiftLeft (front g s z q m w i (size j) j) (Nat.mul 384 v) else 0

end

/-! ## The tests -/

section
variable (g : Grid) (h : Params) (q : Plan) (size : Nat → Nat) (s : Store)

/-- The divisor for one end. A full row leaves out two roots. -/
def dividing (z : Bool) (m w : Nat) : Nat :=
  Nat.sub h.g (Nat.mul (bif Nat.beq w m then 2 else 1) (side z h.root))

noncomputable def grossWord (z : Bool) (m w i b c : Nat) : Nat :=
  Nat.add (Nat.add (gathered g s z q size m w i b c) (rightBlock g s z m w i b c))
    (bif Nat.beq w m then Nat.mul (cells c (atNat ((g.row i).x (Nat.sub m 1)) fun u ↦ edge s z u b))
      (side z h.root) else 0)

noncomputable def claimedWord (z : Bool) (m w i b c : Nat) : Nat :=
  Nat.add (Nat.mul (cells c (step g s z m i b)) (Nat.add (dividing h z m w) (side z h.root)))
    (bif Nat.beq w m then Nat.mul (cells c (edge s z i b)) (side z h.root) else 0)

/-- Both quotients of 32 columns. -/
noncomputable def quotients (m w i b c : Nat) : Bool :=
  under 384 32 100 (dividing h false m w) (grossWord g h q size s false m w i b c)
      (claimedWord g h s false m w i b c) &&
    under 384 32 100 (dividing h true m w) (claimedWord g h s true m w i b c)
      (grossWord g h q size s true m w i b c)

/-- The addresses of a row. The product that a full row leaves out needs `y m = i`. -/
def cutsOk (m w i : Nat) : Bool :=
  Nat.blt 0 m && Nat.ble m 18 && Nat.ble w m && Nat.beq ((g.row i).x 0) 0 && Nat.beq ((g.row i).y 0) 0 &&
    Nat.beq ((g.row i).x m) i && (bif Nat.beq w m then Nat.beq ((g.row i).y m) i else true) &&
    every (Nat.succ m) (fun k ↦ Nat.blt ((g.row i).x k) g.height && Nat.blt ((g.row i).y k) g.height &&
      (bif Nat.ble w k then Nat.beq ((g.row i).y k) ((g.row i).y w) else true)) &&
    every m (fun k ↦ atNat ((g.row i).x (Nat.succ k)) fun u ↦
      Nat.beq (g.row u).key.length (Nat.succ k) && Nat.beq ((g.row u).x k) ((g.row i).x k)) &&
    every w (fun k ↦ atNat ((g.row i).y (Nat.succ k)) fun u ↦
      Nat.beq ((g.row u).y k) ((g.row i).y k))

/-- The words of all rows that row `i` reads. -/
def linesOk (m w i : Nat) : Bool :=
  every (Nat.succ m) (fun k ↦ atNat ((g.row i).x k) (lineOk s g.breadth)) &&
    every (Nat.succ w) (fun k ↦ atNat ((g.row i).y k) (lineOk s g.breadth)) &&
    every m (fun k ↦ atNat ((g.row i).x (Nat.succ k)) (chainOk g s k))

noncomputable def turnsOk (m w i : Nat) : Bool := every g.breadth fun j ↦
  (q.turns j).all fun v ↦ atNat ((g.col j).y v) fun l ↦
    riseOk g s false m w i l && riseOk g s true m w i l

noncomputable def rowOk (i : Nat) : Bool :=
  atNat (g.row i).key.length fun m ↦ atNat (letter g i) fun w ↦
    cutsOk g m w i && linesOk g s m w i && turnsOk g q s m w i &&
      Nat.ble (dividing h false m w) (Nat.pow 2 100) && Nat.ble (dividing h true m w) (Nat.pow 2 100) &&
      every (wordCount g.breadth) fun b ↦ atNat b fun b ↦
        quotients g h q size s m w i b 0 && quotients g h q size s m w i b 1

/-- Check that size zero identifies column zero and positive sizes decrease by one along a tail. -/
def sizesOk : Bool := (g.col 0).key.isEmpty && every g.breadth fun j ↦
  bif Nat.beq (size j) 0 then Nat.beq j 0 else !(Nat.beq j 0) &&
    Nat.beq (Nat.succ (atNat (q.tail j) size)) (size j)

/-- The rows `a, …, b-1` in all columns. -/
noncomputable def rowsOk (a b : Nat) : Bool :=
  Nat.beq s.step 64 && Nat.blt 0 g.breadth && sizesOk g q size &&
    every (Nat.sub b a) fun i ↦ atNat (Nat.add a i) (rowOk g h q size s)

/-! ## The tests that do not depend on the rows -/

/-- All fields of `Plan.Fits` for column `j`. -/
def columnOk (j : Nat) : Bool :=
  atNat (g.col j).key.length fun n ↦ atNat (q.tail j) fun t ↦
    Nat.ble n 18 && Nat.beq ((g.col j).x 0) j && Nat.beq ((g.col j).y 0) 0 && Nat.beq ((g.col j).x n) 0 &&
      Nat.beq ((g.col j).y n) j &&
      every (Nat.succ n) (fun v ↦ Nat.blt ((g.col j).x v) g.breadth && Nat.blt ((g.col j).y v) g.breadth) &&
      (bif Nat.beq n 0 then true else
        Nat.beq t ((g.col j).x 1) && Nat.beq (Nat.succ (g.col t).key.length) n) &&
      decide (q.turns j).Nodup &&
      (q.turns j).all (fun v ↦ Nat.ble 1 v && Nat.blt v n &&
        Nat.beq ((g.col ((g.col j).y v)).x 1) ((g.col t).y (Nat.sub v 1))) &&
      every (Nat.sub n 1) fun v ↦ Nat.beq ((g.col j).x (Nat.succ v)) ((g.col t).x v) &&
        ((q.turns j).any (Nat.beq (Nat.succ v)) || Nat.beq ((g.col j).y (Nat.succ v)) ((g.col t).y v))

def planOk : Bool := every g.breadth fun j ↦ atNat j (columnOk g q)

/-- The words of row zero against column zero. -/
def zeroOk : Bool := every g.breadth fun j ↦ atNat j fun j ↦ atNat (g.axis j) fun a ↦
  Nat.beq (s.total 0 j).lo (box (s.zero a)).lo && Nat.beq (s.total 0 j).hi (box (s.zero a)).hi

end

/-- The cuts of column `j` at which the left column is not the one of the tail, last cut first. -/
noncomputable def turnList (g : Grid) (t j n : Nat) : List Nat :=
  Nat.rec (motive := fun _ ↦ List Nat) [] (fun v l ↦
    bif Nat.beq ((g.col j).y (Nat.succ v)) ((g.col t).y v) then l else Nat.succ v :: l) n

/-- The plan that the addresses give. `size` is the length of a column. -/
noncomputable def planned (g : Grid) (size : Nat → Nat) : Plan where
  tail j := (g.col j).x 1
  turns j := atNat ((g.col j).x 1) fun t ↦ turnList g t j (Nat.sub (size j) 1)

end Domino.Checker.Direct.Chart.Whole.Rowwise
