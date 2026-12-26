module

public import Growth1324.Lower.Finite.Bills.FirstPage

/-! # Refusals of the payments on the real page

The page has 64 labels. In lanes 0, 41 and 79 the row test refuses one unit more in the
lower field or one less in the difference field. Three changes pass the arithmetic of a row or of the page,
and they are shown as such: a larger difference, a bit above the layout, and two sites exchanged in every word.
The word test rejects the high bit, and at least one site start test detects the exchange.
The larger difference at row 63 passes the page test. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.BillTest.Real
open Finset Checker Checker.Direct Rule PackedSite SiteWords SiteWords.Real
noncomputable section

/-! ## Changed words -/

/-- The bills with the word of one label changed. -/
def swapWord (j : ℕ) (f : ℕ → ℕ) (i : ℕ) : Option ℕ := bif Nat.beq i j then (bills.get i).map f else bills.get i

/-- The payments of the page with the word of one label changed. -/
def after (j : ℕ) (f : ℕ → ℕ) : BillLanes := lanesOf (swapWord j f) fees.get seedWord

/-- One unit at bit `s` of the lane of a site. -/
def unitAt (a s : ℕ) : ℕ := 2^(192*a+s)

/-- The lanes of two sites exchanged. -/
def trade (a b z : ℕ) : ℕ :=
  z+(digit z a*radix^b+digit z b*radix^a)-(digit z a*radix^a+digit z b*radix^b)

def rowOk (W : BillLanes) (j : ℕ) : Bool := lanesOk W rows 1 j

/-- The helper changes nothing by itself. -/
theorem unchanged : ∀ j ∈ range 64, rowOk (after j id) j = true := by decide +kernel

/-- **One unit.** Each row rejects a unit increase at bit 0 and a unit decrease at bit 104 in the first, a
middle and the last lane. -/
theorem lower_up : ∀ a ∈ [0,41,79], ∀ j ∈ range 64, rowOk (after j (· + unitAt a 0)) j = false := by
  decide +kernel

theorem upper_down : ∀ a ∈ [0,41,79], ∀ j ∈ range 64, rowOk (after j (· - unitAt a 104)) j = false := by
  decide +kernel

/-- A difference one unit larger only weakens its own row, and every row accepts it. A longer label refuses it for
the label `1`. For the label with the greatest bill no row does, so the arithmetic alone accepts that change. -/
theorem difference_up : (∀ j ∈ range 64, rowOk (after j (· + unitAt 41 104)) j = true) ∧
    lanesOk (after 0 (· + unitAt 41 104)) rows 64 0 = false ∧
    lanesOk (after 63 (· + unitAt 41 104)) rows 64 0 = true := by decide +kernel

/-- **A bit above the layout.** No form reads it, so the payments accept it. The test of the words refuses it, in
lanes 0, 41 and 79 and past the last lane. The row check samples row 63 and lane 41. -/
theorem bit_above : (∀ j ∈ range 64, ∀ z ∈ bills.get j, billWord z = true ∧
      ∀ s ∈ [unitAt 0 156,unitAt 41 156,unitAt 79 156,unitAt 79 191,unitAt 80 0], billWord (z+s) = false) ∧
    rowOk (after 63 (· + unitAt 41 156)) 63 = true := by decide +kernel

/-- Set bit 104 in discount lanes 0 and 79 for four sources. Clear lane 41 in both kinds of words. -/
theorem bit_above_fee : (∀ q ∈ [0,1,818,2399], ∀ z ∈ fees.get q, feeWord z = true ∧
      feeWord (z+unitAt 0 104) = false ∧ feeWord (z+unitAt 79 104) = false ∧
      feeWord (z-digit z 41*radix^41) = false) ∧
    ∀ j ∈ range 64, ∀ z ∈ bills.get j, billWord (z-digit z 41*radix^41) = false := by decide +kernel

/-- **Two sites exchanged** in the word of one label: refused for every label. -/
theorem sites_exchanged : ∀ x ∈ ([(0,79),(1,2),(40,41)] : List (ℕ × ℕ)), ∀ j ∈ range 64,
    rowOk (after j (trade x.1 x.2)) j = false := by decide +kernel

/-- The same exchange in every bill, every discount and the seed. The payments of the whole page accept it, since
they do not know which site a lane is. The start of site 0 or of site 79 refuses it. -/
theorem exchanged_everywhere :
    let W := lanesOf (fun i ↦ (bills.get i).map (trade 0 79)) (fun q ↦ (fees.get q).map (trade 0 79))
      (trade 0 79 seedWord)
    lanesOk W rows 64 0 = true ∧
    (startOk (W.site 0) ⟨chainAt 0,11125177934813463,fun _ ↦ 0⟩ 2891032494135920 1125177934813463 0 &&
      startOk (W.site 79) ⟨chainAt 79,11125177934813463,fun _ ↦ 0⟩ 2891032494135920 1125177934813463 0) = false := by
  decide +kernel

/-- The upper bill in the place of the lower one, and a word whose second part of the lower bill is cleared. -/
theorem wrong_part : (∀ j ∈ range 64,
      rowOk { lanes with lo := fun i ↦ bif Nat.beq i j then lanes.hi i else lanes.lo i } j = false) ∧
    rowOk (after 63 fun z ↦ z-slice z 52 52*2^52) 63 = false := by decide +kernel

/-! ## Missing words -/

/-- A missing bill, a missing discount, and a missing bill of a beginning. -/
theorem missing : (∀ j ∈ range 64,
      rowOk (lanesOf (fun i ↦ bif Nat.beq i j then none else bills.get i) fees.get seedWord) j = false) ∧
    (∀ j ∈ range 64, rowOk (lanesOf bills.get (fun q ↦ bif Nat.beq q (cell j).source then none else fees.get q)
      seedWord) j = false) ∧
    ∀ i ∈ [0,2,7,14,18,22,26,29,31,46,51,56,60],
      rowOk (lanesOf (fun k ↦ bif Nat.beq k i then none else bills.get k) fees.get seedWord) 63 = false := by
  decide +kernel

/-- A bank with a word too few or too many, or with other numbers. -/
theorem missing_word : bills.holds billWord 0 65 = false ∧ bills.holds billWord 1 64 = false ∧
    bills.holds billWord 0 63 = false ∧
    (Bank.fork 63 bills bills).holds billWord 0 64 = false ∧ bills.get 64 = none := by decide +kernel

/-! ## Rows -/

/-- One stored row changed. -/
def change (j : ℕ) (f : BillRow → BillRow) (i : ℕ) : Option BillRow :=
  bif Nat.beq i j then (rows i).map f else rows i

def cutCount (j : ℕ) : ℕ := ((rows j).map fun r ↦ r.cuts.length).getD 0

/-- Exchange the ends at each of the 458 cuts except row 0, cut 0. -/
theorem exchanged_ends : ((List.range 64).map cutCount).sum = 458 ∧
    ∀ j ∈ range 64, ∀ i ∈ range (cutCount j), (j,i) ≠ (0,0) → lanesOk lanes (change j fun r ↦
      { r with cuts := r.cuts.modify i fun c ↦ { c with left := c.right, right := c.left } }) 1 j = false := by
  decide +kernel

/-- Substitute the next budget cyclically, testing every row except 61. -/
theorem other_budget : ∀ j ∈ range 64, j ≠ 61 → lanesOk lanes (change j fun r ↦
    { r with budget := Int.ofNat (cell ((j+1)%64)).budget }) 1 j = false := by decide +kernel

/-- Raise lane 41 of every stored discount by one. Rows 63 and 0 fail,
and row 1 passes. -/
theorem fee_up : let W := lanesOf bills.get (fun q ↦ (fees.get q).map (· + unitAt 41 0)) seedWord
    rowOk W 63 = false ∧ rowOk W 0 = false ∧ rowOk W 1 = true := by decide +kernel

/-- **The two skipped labels.** With their real budget, source and run, even a lower bill of zero is refused, at the
greatest difference that a word can hold. These two tests use one proposed bill word. -/
theorem skipped_labels : ∀ x ∈ ([(120757904230445789,120757904230446143),
      (124383180830979602,124383180830979951)] : List (ℕ × ℕ)),
    (BillRow.mk 40384451501174451 818 0 [⟨0,0,Int.ofNat x.1,Int.ofNat x.2⟩]).paidLanes
      (lanesOf (fun i ↦ bif Nat.beq i 64 then some (D4Pack.rep ((2^52-1)*2^104)) else bills.get i) fees.get
        seedWord) 64 = false := by decide +kernel

/-! ## The start of the sites -/

/-- Both bills of the seed are sharp at every site, and so is the number `a`. The old seed budget is refused at
every site. A missing discount of the seed is refused. -/
theorem start_refused : ∀ a : Fin 80,
    let C : ℤ → ChainTable := fun x ↦ ⟨chainAt a.val+x,11125177934813463,fun _ ↦ 0⟩
    let W := fun z ↦ (lanesOf bills.get fees.get z).site a
    startOk (W (seedWord+unitAt a.val 0)) (C 0) 2891032494135920 1125177934813463 0 = false ∧
    startOk (W (seedWord-unitAt a.val 104)) (C 0) 2891032494135920 1125177934813463 0 = false ∧
    startOk (W seedWord) (C 1) 2891032494135920 1125177934813463 0 = false ∧
    startOk (W seedWord) (C 0) 2891032493643304 1125177934813463 0 = false ∧
    startOk (W seedWord) (C 0) 2891032494135920 1125177934813463 2400 = false ∧
    startOk (W seedWord) (C 0) 2891032494135920 1125177934813463 0 = true := by decide +kernel

end
end Domino.Motif.Bind.BillTest.Real
