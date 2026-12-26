module

public import Growth1324.Lower.Finite.Sites.Packing.PackedArithmetic
public import Mathlib.Algebra.BigOperators.Intervals

/-! # The stages of the quote payment, in numbers only

A price of two codes is a double sum over their complete root parts. This file fixes how the numbers are stored and what each stage
computes. It names no chart, no code and no table. The join proves that the stored numbers are present and that they are those of the
chart, and it alone uses `Ledger.eval`.

`L` is the width of a lane, `G` that of a gain and `W` that of a weight. They stay variables here.
-/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.QuoteLanes
open Bind.Rule.Lanes (pack lane)

/-- `10^24`, the unit of the chart. -/
def one : ℕ := 1000000000000000000000000

/-! ## Stored numbers -/

/-- Lower end of the cell in lane `j` of a chart row: 192 bits for each column, the lower end in the first 128. -/
def low (A j : ℕ) : ℕ := A >>> (192*j) % 2^128
/-- Upper end of the same cell: the last 64 bits hold the difference. -/
def high (A j : ℕ) : ℕ := A >>> (192*j) % 2^128+A >>> (192*j+128) % 2^64

/-- The column of part `v`, and the column of its tail: 24 bits for each part. -/
def col (I v : ℕ) : ℕ := I >>> (24*v) % 2^12
def back (I v : ℕ) : ℕ := I >>> (24*v+12) % 2^12
/-- The gain of part `v`. -/
def gain (G R v : ℕ) : ℕ := R >>> (G*v) % 2^G

/-- A line: the number of its parts in 8 bits, then for each part its number in 12 bits and its weight in `W` bits. -/
def size (l : ℕ) : ℕ := l % 2^8
def partOf (W l t : ℕ) : ℕ := l >>> (8+(12+W)*t) % 2^12
def weight (W l t : ℕ) : ℕ := l >>> (20+(12+W)*t) % 2^W

/-! ## What each stage computes -/

/-- **Stage 2.** The mixed term of one part with part `v`. `A` is the chart row of the part and `B` the row of its tail, `own` is its gain
and `d` the common divisor. The subtraction stops at zero, as in `Checker.Direct.mixed`. -/
def mixAt (G d A B I R own v : ℕ) : ℕ :=
  (low A (col I v)+low B (back I v)-high B (col I v)-high A (back I v))*one/d+own*gain G R v/one

/-- **Stage 3.** The sum over the parts of the line `l`, in lane `v`. -/
def sumAt (W : ℕ) (e : ℕ → ℕ → ℕ) (l v : ℕ) : ℕ :=
  ∑ t ∈ Finset.range (size l), weight W l t*e (partOf W l t) v

/-- **Stage 4.** The price of the row with sums `T` against the line `l`. -/
def priceAt (L W T l : ℕ) : ℕ :=
  (∑ t ∈ Finset.range (size l), weight W l t*(lane L T (partOf W l t)/one))/100000000000000000000000000000000

end Domino.Motif.QuoteLanes
