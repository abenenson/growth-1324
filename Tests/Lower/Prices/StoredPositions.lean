module

public import Growth1324.Lower.Finite.Pages.Quotes.QuoteCover
public import Tests.Lower.Prices.AcceptedPages

/-! # Controls for the stored positions and for the raw cap

Four synthetic rows and one shard of four columns, stored after an unrelated shard, so that
every index of a position matters. No row of a table is used. In each refused list the shards
stay the same. The position tests keep the quotes fixed, while `cap_refused` lowers one quote.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Shard.Cut.CoverHand
open Domino.Matched Domino.Tier Rows Accept Cover
open Axes (S)
open Domino.Checker (Mark dot)
noncomputable section

/-! ## The raw cap on one lane -/

/-- Budgets one and one, score zero and a credit of one: the claim `1 ≤ 1`. -/
def fullPage : Page := ⟨1,D*S*den,0,D,o,o,0⟩
def fullRow : Mark := ⟨D,10^8,0⟩
def fullPartner : Mark := ⟨D,0,0⟩

/-- A cap on the credit after division by `cut`, against the undivided quote. -/
def dividedCap (f d : ℕ) (c : Column) (p : Page) (k : ℕ) : Bool :=
  Nat.ble (p.credit d c k/cut) (f*(D^3*S*B*d) + p.debit k)

/-- The guard accepts the page, so its lane is paid. -/
theorem full_guarded : verdict 1 den (col 100) fullPage (honest den (col 100) fullPage [0]) =
    ([],true) := by decide +kernel
theorem full_paid : Claim den (col 100) fullPage 0 := verdict_paid full_guarded Nat.one_pos

/-- At a quote of one tick the divided credit passes its cap and the raw cap refuses. The raw
cap accepts the quote one, and refuses the quote one tick below it. -/
theorem full_caps : dividedCap 1 den (col 100) fullPage 0 = true ∧
    laneOk fullRow fullPartner 1 den (col 100) fullPage 0 = false ∧
    laneOk fullRow fullPartner D den (col 100) fullPage 0 = true ∧
    laneOk fullRow fullPartner (D-1) den (col 100) fullPage 0 = false := by decide +kernel

/-- The left side of `capped_real` on this lane. -/
def fullValue : ℝ := ((col 100).budget:ℝ)/D * (((field fullPage.budget 64 0 : ℕ):ℝ)/D) *
  Real.exp ((fullPage.score (col 100) 0:ℝ)/D)

theorem full_value : fullValue = 1 := by
  have b : (col 100).budget = D := by decide +kernel
  have p : field fullPage.budget 64 0 = D := by decide +kernel
  have z : fullPage.score (col 100) 0 = 0 := by decide +kernel
  rw [fullValue,b,p,z,Int.cast_zero,zero_div,Real.exp_zero,div_self D_pos.ne',one_mul,one_mul]

/-- With the divided cap `capped_real` would say `1 ≤ 10^-16`. -/
theorem full_false : ¬ fullValue ≤ ((1:ℕ):ℝ)/D := by
  rw [full_value,Nat.cast_one]
  exact not_le.mpr ((div_lt_one D_pos).mpr (Nat.one_lt_cast.mpr (by decide +kernel)))

/-! ## Four rows -/

/-- Budgets 0.35, 0.34, 0.33 and 0.32. No two rows agree in a budget. -/
def marks : List (List ℕ × Mark) := [
  ([],⟨35*10^14,10^7,0⟩),([1],⟨34*10^14,-10^7,2*10^7⟩),
  ([2],⟨33*10^14,0,-10^7⟩),([3],⟨32*10^14,3*10^6,10^6⟩)]
def mark (i : ℕ) : Mark := (marks.map Prod.snd).getD i ⟨0,0,0⟩

/-- Quotes from 0.16 to 0.1633, all different. -/
def offer (i j : ℕ) : ℕ := (1600+10*i+j)*10^12

def lift (z : ℤ) : ℕ := (z+9223372036854775808).toNat

/-- Row `i` against the partners `js`. The credit of each lane is exactly its quote. -/
def pairPage (i : ℕ) (js : List ℕ) : Page :=
  ⟨js.length,put 192 (js.map fun j ↦ offer i j*S*den),0,put 64 (js.map fun j ↦ (mark j).budget),
    put 64 (js.map fun j ↦ lift (mark j).x),put 64 (js.map fun j ↦ lift (mark j).y),0⟩
def pairCol (i : ℕ) : Column :=
  ⟨(mark i).budget,(mark i).x,(mark i).y,0,[pairPage i [0,1,2],pairPage i [3]]⟩
def pairs : Shard := ⟨den,[0,1,2,3].map pairCol⟩

/-- Honest rows for every page, with one list of exceptions. -/
def packOf (lens : List ℕ) (s : Shard) (miss : List ℕ) : Pack :=
  ⟨lens,s,s.cols.map fun c ↦ c.pages.map fun p ↦ honest s.den c p miss⟩
def packs : List Pack := [⟨[4,1],table,Accept.rows⟩,packOf [3,1] pairs []]

theorem packs_ok : packsOk Bank.shortC Bank.shortF packs = true := by decide +kernel

/-! ## Stored positions -/

/-- Row `i` is column `i` of shard 1. Partner 3 is alone on the second page. -/
def lines : List Line := [
  ⟨1,0,[⟨0,0⟩]⟩,
  ⟨1,1,[⟨0,0⟩,⟨0,1⟩]⟩,
  ⟨1,2,[⟨0,0⟩,⟨0,1⟩,⟨0,2⟩]⟩,
  ⟨1,3,[⟨0,0⟩,⟨0,1⟩,⟨0,2⟩,⟨1,0⟩]⟩]

def reads (ls : List Line) : Bool := coverOk marks offer (packs.map Pack.shard) ls

theorem lines_ok : reads lines = true := by decide +kernel
theorem lines_cover : Covers marks offer (packs.map Pack.shard) := covers_of_lines lines_ok

/-- For each pair with `j ≤ i`, the real product is at most the quote. -/
theorem pairs_real (i j : Fin marks.length) (le : j ≤ i) :
    ((marks.get i).2.budget:ℝ)/D * (((marks.get j).2.budget:ℝ)/D) *
      Real.exp ((dot (marks.get i).2 (marks.get j).2:ℝ)/D) ≤ (offer i.val j.val:ℝ)/D :=
  guarded_real Bank.bank_ok Bank.short_ok packs_ok lines_ok le

/-- A position of another pair: the lane of partner 0 for the pair `(1,1)`, the lane of partner
2 for `(3,3)`, row 1 read in the column of row 0, and row 0 read in the unrelated shard. -/
theorem wrong_refused :
    [reads (lines.set 1 ⟨1,1,[⟨0,0⟩,⟨0,0⟩]⟩),
      reads (lines.set 3 ⟨1,3,[⟨0,0⟩,⟨0,1⟩,⟨0,2⟩,⟨0,2⟩]⟩),
      reads (lines.set 1 ⟨1,0,[⟨0,0⟩,⟨0,1⟩]⟩),
      reads (lines.set 0 ⟨0,0,[⟨0,0⟩]⟩)] = List.replicate 4 false := by decide +kernel

/-- An omitted position: the last pair, a middle pair, the last row, the first row, all rows. -/
theorem omitted_refused :
    [reads (lines.set 3 ⟨1,3,[⟨0,0⟩,⟨0,1⟩,⟨0,2⟩]⟩),
      reads (lines.set 3 ⟨1,3,[⟨0,0⟩,⟨0,1⟩,⟨1,0⟩]⟩),
      reads (lines.take 3),reads (lines.drop 1),reads []] = List.replicate 5 false := by
  decide +kernel

/-- A position too many: one more spot in a row, and one more row. -/
theorem surplus_refused :
    [reads (lines.set 0 ⟨1,0,[⟨0,0⟩,⟨0,1⟩]⟩),reads (lines ++ [⟨1,3,[⟨0,0⟩]⟩])] =
      List.replicate 2 false := by decide +kernel

/-- Swapped positions: two lanes of a page, two lanes of different pages, and the columns of
rows 0 and 1 with their spots left in place. -/
theorem swapped_refused :
    [reads (lines.set 1 ⟨1,1,[⟨0,1⟩,⟨0,0⟩]⟩),
      reads (lines.set 3 ⟨1,3,[⟨0,0⟩,⟨0,1⟩,⟨1,0⟩,⟨0,2⟩]⟩),
      reads ((lines.set 0 ⟨1,1,[⟨0,0⟩]⟩).set 1 ⟨1,0,[⟨0,0⟩,⟨0,1⟩]⟩),
      reads lines.reverse] = List.replicate 4 false := by decide +kernel

/-- One index beyond its range: shard 2 of 2, column 4 of 4, page 2 of 2, lane 3 of 3 and lane 1
of 1. -/
theorem range_refused :
    [reads (lines.set 0 ⟨2,0,[⟨0,0⟩]⟩),reads (lines.set 0 ⟨1,4,[⟨0,0⟩]⟩),
      reads (lines.set 0 ⟨1,0,[⟨2,0⟩]⟩),reads (lines.set 0 ⟨1,0,[⟨0,3⟩]⟩),
      reads (lines.set 3 ⟨1,3,[⟨0,0⟩,⟨0,1⟩,⟨0,2⟩,⟨1,1⟩]⟩)] = List.replicate 5 false := by
  decide +kernel

/-- A page that stores four lanes and claims three. The lane test accepts the numbers of lane 3,
which the guard never reads. The position is refused because the page does not claim it. -/
def tailPage : Page := {pairPage 3 [0,1,2,3] with n := 3}
def tailCol : Column := {pairCol 3 with pages := [tailPage]}
theorem unclaimed_refused : laneOk (mark 3) (mark 3) (offer 3 3) den tailCol tailPage 3 = true ∧
    spotOk (mark 3) (mark 3) (offer 3 3) den tailCol ⟨0,3⟩ = false ∧
    spotOk (mark 3) (mark 2) (offer 3 2) den tailCol ⟨0,2⟩ = true := by decide +kernel

/-! ## The cap in the cover -/

/-- The quotes with the pair `t` one tick lower. -/
def below (t : ℕ × ℕ) (i j : ℕ) : ℕ :=
  bif Nat.beq i t.1 && Nat.beq j t.2 then offer i j-1 else offer i j

/-- Right positions do not excuse a credit above the quote, for any of the ten pairs. -/
theorem cap_refused : ([(0,0),(1,0),(1,1),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3)].map
    fun t ↦ coverOk marks (below t) (packs.map Pack.shard) lines) = List.replicate 10 false := by
  decide +kernel

end
end Domino.Shard.Cut.CoverHand
