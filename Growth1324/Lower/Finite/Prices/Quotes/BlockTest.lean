module

public import Growth1324.Lower.Finite.Prices.Quotes.StoredLines
public import Growth1324.Lower.Finite.Prices.Quotes.RowArithmetic
public import Growth1324.Lower.Finite.Prices.Quotes.ShardPages
public import Growth1324.Lower.Data.Prices.Quotes.Table

/-! # The kernel test of a block of rows

`blockOk b a k` pays the rows `a, …, a+k-1`. It builds one word of mixed terms for each part of these rows, with `64*b` lanes, one word of
sums for each row, and compares each price with the stored quote. `block_paid` turns it into the premise `payment` of these rows, for
every menu whose lines are stored.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart
open Checker.Direct.Chart
open Growth1324.Lower
open QuoteLanes (one size partOf weight sumAt priceAt mixAt gain mixWord sumWord rowTest mixWord_eq mixAt_lt sumWord_lane rowTest_ok)
open Bind.Rule.Lanes (pack lane)
open PageCells (quote)

/-- The mixed terms of part `u` against the first `64*b` parts, packed in 256-bit fields. -/
noncomputable def terms (b u : ℕ) : ℕ :=
  atNat (ownRow u) fun A ↦ atNat (tailRow u) fun B ↦ atNat places fun I ↦ atNat gains fun R ↦ atNat (gain 104 R u) fun o ↦
    mixWord 256 104 den A B I R o b

theorem terms_eq (b u : ℕ) : terms b u = pack 256 (64*b) (term u) := by
  rw [terms,atNat_eq,atNat_eq,atNat_eq,atNat_eq,atNat_eq,mixWord_eq]
  rfl

theorem term_lt (u v : ℕ) : term u v < 2^130 :=
  mixAt_lt (by decide) (by decide) (Nat.mod_lt _ (Nat.two_pow_pos 104))

/-- All parts of the first `k` lines are among the first `n`. -/
noncomputable def linesIn (n k : ℕ) : Bool := every k fun j ↦ atNat j fun j ↦ atNat (line j) (partsIn n)

noncomputable def rowOk (b i : ℕ) : Bool :=
  atNat (line i) fun l ↦ atNat (sumWord 104 (terms b) l) fun T ↦ rowTest 256 104 T line (quote Data.Quotes.all i) (Nat.succ i)

/-- The test of the rows `a, …, a+k-1`. -/
noncomputable def blockOk (b a k : ℕ) : Bool :=
  atNat (Nat.mul 64 b) (fun n ↦ atNat (Nat.add a k) (linesIn n)) && every k fun i ↦ atNat (Nat.add a i) (rowOk b)

theorem row_paid {b i j : ℕ} (ok : rowOk b i = true) (other : partsIn (64*b) (line j) = true)
    (le : j ≤ i) : (∑ s ∈ Finset.range (size (line j)), weight 104 (line j) s*
      (sumAt 104 term (line i) (partOf 104 (line j) s)/one))/100000000000000000000000000000000 = quote Data.Quotes.all i j := by
  rw [rowOk,atNat_eq,atNat_eq] at ok
  have h := rowTest_ok ok j (Nat.lt_succ_of_le le)
  rw [← h,priceAt]
  refine congrArg (· / _) (Finset.sum_congr rfl fun s hs ↦ ?_)
  rw [sumWord_lane (L := 256) (n := 64*b) (a := 130) (e := term) (by decide) (fun t _ ↦ terms_eq b _) (fun t _ v _ ↦ term_lt _ v)
    (partsIn_get other (Finset.mem_range.mp hs))]

/-- **The premise `payment` for a block of rows.** -/
theorem block_paid {ps : List (Checker.Direct.Code × Checker.Mark)} (lined : Lined ps) {b a k : ℕ} (ok : blockOk b a k = true) :
    ledger.block ps (quote Data.Quotes.all) a k = true := by
  rw [blockOk,atNat_eq,atNat_eq,Bool.and_eq_true] at ok
  have inside (j : ℕ) (hj : j < a+k) : partsIn (64*b) (line j) = true := by
    have x := Grid.every_iff.mp ok.1 j hj
    rwa [atNat_eq,atNat_eq] at x
  refine block_of lined fun i lo hi j le ↦ ?_
  have x := Grid.every_iff.mp ok.2 (i-a) (by omega)
  rw [atNat_eq,show Nat.add a (i-a) = i from Nat.add_sub_of_le lo] at x
  exact row_paid x (inside j (by omega)) le

end Domino.Motif.TreeChart
