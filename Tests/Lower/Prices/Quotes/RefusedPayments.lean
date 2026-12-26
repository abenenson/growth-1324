module

public import Growth1324.Lower.Finite.Prices.Quotes.SourceLines
public import Growth1324.Lower.Finite.Prices.Quotes.BlockTest

/-! # Refusals of the quote payment

Row 20 is tested with one alteration rule at a time. The same test accepts it undamaged.

The price uses rounded sums. This test does not check a one-unit change to a cell of
the chart. The two changes add `2^64` or `2^127` at the selected column of the respective row words.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart.QuoteRefuse
open Checker.Direct (Code mixed)
open Checker.Direct.Chart
open Growth1324.Lower
open QuoteLanes (one col back gain weight partOf size mixWord sumWord rowTest)
open Bind.Ticks.Real (marksWord)
open PageCells (quote)

/-- Compare the sums from `l` and `E` with quotes `q` against the first `n` lines. -/
noncomputable def row (l : ℕ) (E q : ℕ → ℕ) (n : ℕ) : Bool :=
  atNat l fun l ↦ atNat (sumWord 104 E l) fun T ↦ rowTest 256 104 T line q n

theorem row_same (b i : ℕ) : row (line i) (terms b) (quote Data.Quotes.all i) (Nat.succ i) = rowOk b i := rfl

/-- The quotes with number `t` replaced by `f` of it. -/
noncomputable def put (q : ℕ → ℕ) (t : ℕ) (f : ℕ → ℕ) (j : ℕ) : ℕ := bif Nat.beq j t then f (q j) else q j

/-- The terms of part `u` with `x` added to the row of the part and `y` to the row of its tail. -/
noncomputable def bent (b x y u : ℕ) : ℕ :=
  mixWord 256 104 den (Nat.add (ownRow u) x) (Nat.add (tailRow u) y) places gains (gain 104 gains u) b

/-! ## Quotes -/

/-- As stored, one unit up, one unit down, and replaced by zero. -/
theorem quotes : [row (line 20) (terms 1) (quote Data.Quotes.all 20) 21,
    row (line 20) (terms 1) (put (quote Data.Quotes.all 20) 7 Nat.succ) 21,
    row (line 20) (terms 1) (put (quote Data.Quotes.all 20) 7 Nat.pred) 21,
    row (line 20) (terms 1) (put (quote Data.Quotes.all 20) 7 fun _ ↦ 0) 21] = [true,false,false,false] := by decide +kernel

/-! ## Cells -/

/-- The same row with untouched cells, then with `2^64` added at the column of part 0 in each own row read. -/
theorem cells : [row (line 20) (bent 1 0 0) (quote Data.Quotes.all 20) 21,
    row (line 20) (bent 1 (Nat.shiftLeft (2^64) (192*col places 0)) 0) (quote Data.Quotes.all 20) 21] = [true,false] := by decide +kernel

/-- **A difference that would go below zero.** Both ends of the tail cell are raised by `2^127`, so `x+t` is below `y+z`. The term is then
the product of the gains alone, as in `Direct.mixed`, and not a wrapped number, and the price is refused. -/
theorem stopped : (atNat (ownRow 1) fun A ↦ atNat (Nat.add (tailRow 1) (Nat.shiftLeft (2^127) (192*col places 1))) fun B ↦
      Nat.blt (Nat.add (QuoteLanes.low A (col places 1)) (QuoteLanes.low B (back places 1)))
        (Nat.add (QuoteLanes.high B (col places 1)) (QuoteLanes.high A (back places 1)))) = true ∧
    (atNat (bent 1 0 (Nat.shiftLeft (2^127) (192*col places 1)) 1) fun w ↦
      Nat.beq (Nat.mod (Nat.shiftRight w 256) (2^256)) (Nat.div (Nat.mul (gain 104 gains 1) (gain 104 gains 1)) one)) = true ∧
    row (line 20) (bent 1 0 (Nat.shiftLeft (2^127) (192*col places 1))) (quote Data.Quotes.all 20) 21 = false := by decide +kernel

/-! ## Parts and lines -/

/-- Part 7 as stored, with the column after its own, with the column after that of its tail, and with a gain one unit off. -/
theorem parts : [partOk places gains 7,partOk (Nat.add places (2^(24*7))) gains 7,partOk (Nat.add places (2^(24*7+12))) gains 7,
    partOk places (Nat.add gains (2^(104*7))) 7] = [true,false,false,false] := by decide +kernel

/-- Line 20 as stored, with a weight one unit off, with its last part left out, and with the line of another code. -/
theorem lines : [lineIs marksWord 20 (line 20),lineIs marksWord 20 (Nat.add (line 20) (2^20)),lineIs marksWord 20 (Nat.pred (line 20)),
    lineIs marksWord 20 (line 21)] = [true,false,false,false] := by decide +kernel

/-- A row test with a part left out of its own line, and with a weight one unit of `10^16` off. -/
theorem sums : [row (Nat.pred (line 20)) (terms 1) (quote Data.Quotes.all 20) 21,
    row (Nat.add (line 20) (Nat.shiftLeft (10^16) 20)) (terms 1) (quote Data.Quotes.all 20) 21] = [false,false] := by decide +kernel

/-- Hints of another column and another row do not find the cell. -/
theorem hints : [(shared.cache rowHint (fun p ↦ Nat.succ (colHint p)) (key 1) (key 1)).isSome,
    (shared.cache (fun p ↦ Nat.succ (rowHint p)) colHint (key 1) (key 1)).isSome,(db (key 1) (key 1)).isSome] = [false,false,true] := by
  decide +kernel

end Domino.Motif.TreeChart.QuoteRefuse
