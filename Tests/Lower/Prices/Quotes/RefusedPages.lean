module

public import Growth1324.Lower.Finite.Prices.Quotes.Pages.PairLanes
public import Growth1324.Lower.Data.Prices.Quotes.Table
public import Growth1324.Lower.Data.Prices.Packs.SourceMarks
public import Growth1324.Lower.Data.Prices.Packs.ShortPageLanes

/-! # Refusals of the page tests

Row 1775 with partner 0 is the lane tested here. Its quote is
12,648,224,356,504,377. In a sweep of one page the replacement quote 12,648,221,235,876,615 is accepted
and one less is refused. The other damaged inputs are refused by the test that reads them.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.PageCells.Refuse
open Checker.Direct.Chart (Bank)
open Shard.Cut (Pack)
open Shard.Cut.Cover (linesOk Spot Line)
open Full (sweep lane)
open Groups (endOk packs)
open Lines (marks lines)
open Growth1324.Lower.Data (Quotes.all Shards.Partners ShortLists)

/-- The bank with `f` applied to the number under the key `i`. -/
noncomputable def put (t : Bank) (i : Nat) (f : Nat → Nat) : Bank :=
  Bank.rec (motive := fun _ ↦ Bank) (fun k w ↦ .slot k (bif Nat.beq k i then f w else w))
    (fun p _ _ l r ↦ .fork p l r) t

/-- `n` bits from bit `at_` on replaced by `v`. -/
def write (at_ n v w : Nat) : Nat :=
  Nat.add (Nat.sub w (Nat.shiftLeft (slice w at_ n) at_)) (Nat.shiftLeft v at_)

/-! ## Full pages -/

/-- Row 1775 and partner 0: field 8 of word 49,256. -/
theorem place : 1775*(1775+1)/2+0 = 49256*32+8 := by decide
theorem least : quote Quotes.all 1775 0 = 12648224356504377 := by decide +kernel

/-- The sweep passes with this replacement quote and fails one unit below it. -/
theorem edge : [sweep (put Quotes.all 49256 (write 640 80 12648221235876615)) Shards.Partners 0 1775 1,
    sweep (put Quotes.all 49256 (write 640 80 12648221235876614)) Shards.Partners 0 1775 1] = [true,false] := by
  decide +kernel

/-- A missing quote, a partner budget raised by one bit, the budget of the row raised by one bit, and a page
without partners. -/
theorem full_refused : [
    sweep (put Quotes.all 49256 (write 640 80 0)) Shards.Partners 0 1775 1,
    sweep Quotes.all (put Shards.Partners 0 fun w ↦ Nat.add w (Nat.pow 2 61)) 0 1775 1,
    sweep Quotes.all (put Shards.Partners 27 fun w ↦ Nat.add w (Nat.pow 2 (64*47+60))) 0 1775 1,
    sweep Quotes.all Shards.Partners 38 2399 1] = [false,false,false,false] := by decide +kernel

/-! ## Short pages -/

/-- The last page of row 2398 as it is, with an empty list, with a missing quote and with a partner budget raised
by one bit. Its quotes start at field 17 of word 89,961. -/
theorem short_refused : [endOk Quotes.all Shards.Partners ShortLists 2398,
    endOk Quotes.all Shards.Partners (put ShortLists (38*2398+37) fun _ ↦ 0) 2398,
    endOk (put Quotes.all ((2398*2399/2+2368)/32) (write (80*((2398*2399/2+2368)%32)) 80 0)) Shards.Partners ShortLists 2398,
    endOk Quotes.all (put Shards.Partners 37 fun w ↦ Nat.add w (Nat.pow 2 61)) ShortLists 2398] =
    [true,false,false,false] := by decide +kernel

/-! ## Positions, on the first four rows -/

/-- The test of positions of the first group, evaluated, with a quote and a list of lines. -/
noncomputable def positions (f : ℕ → ℕ → ℕ) (ls : List Line) : Bool :=
  linesOk f ((packs Quotes.all Shards.Partners ShortLists 0 1).map Pack.shard) (marks Shards.Partners) 0
    ((marks Shards.Partners).take 4) ls

/-- The real lines, all quotes lowered by one with natural subtraction, two exchanged lanes, an out-of-page lane and a missing line. -/
theorem lines_refused : [positions (quote Quotes.all) (lines 0 1),
    positions (fun i j ↦ Nat.sub (quote Quotes.all i j) 1) (lines 0 1),
    positions (quote Quotes.all) ((lines 0 1).set 1 ⟨0,1,[⟨0,1⟩,⟨0,0⟩]⟩),
    positions (quote Quotes.all) ((lines 0 1).set 1 ⟨0,1,[⟨0,0⟩,⟨0,4⟩]⟩),
    positions (quote Quotes.all) (lines 0 1).dropLast] = [true,false,false,false,false] := by decide +kernel

end Domino.Motif.PageCells.Refuse
