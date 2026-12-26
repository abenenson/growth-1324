module

public import Tests.Lower.Prices.AcceptedPages

/-! # The width check cannot be dropped

Without the bound `2^239` on the stored rate, a borrow crosses the packed row and a false lane
is accepted. The first example uses the certified bank. The second does not read a bank at all.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Shard.Cut.Width
open Domino.Matched Domino.Tier Rows Accept
noncomputable section

/-- `pageRow` without its width check. No reader uses it. -/
def openRow (Cs Fs den : ℕ) (c : Column) (p : Page) (d : Cost.Cells) : Bool :=
  Nat.beq d.n p.n && (Nat.beq d.credit (pack 352 d.column.credit d.n) &&
    (Nat.beq d.debit (pack 352 d.column.debit d.n) &&
      (d.column.bulk (Cost.shortBank Cs Fs) ⟨d.credit,d.debit⟩ d.miss &&
        pageTies den c p d.rate (cellOf d) d.miss)))

/-- The width check is the only difference. -/
theorem pageRow_open (Cs Fs den : ℕ) (c : Column) (p : Page) (d : Cost.Cells) :
    pageRow Cs Fs den c p d = (Cost.fitsOk d && openRow Cs Fs den c p d) := by
  unfold pageRow openRow
  cases Cost.fitsOk d <;> simp only [Bool.true_and,Bool.false_and,Bool.and_false]

/-! ## On the certified bank -/

/-- The row of `Refuse.wide_tied` on a page: rate `2^351+1`, both scores −32, lane 1 listed.
Lane 0 has budget one and no credit. -/
def widePage : Page := ⟨2,put 192 [0,1],0,put 64 [1,0],
  put 64 [o-320000000000000000,o-320000000000000000],put 64 [o,o],0⟩
def wideRow : Cost.Cells := ⟨2,2^351+1,2^352,0,1,0,[1]⟩

theorem wide_open : openRow Bank.shortC Bank.shortF 1 plain widePage wideRow = true := by
  decide +kernel
theorem wide_false : ¬ Claim 1 plain widePage 0 := unpaid_rate (by decide +kernel) (by decide +kernel)
theorem wide_refused : verdict 2 1 plain widePage wideRow = ([.fits],false) := by decide +kernel
/-- With its honest rate the same false page is refused by the packed comparison. -/
theorem wide_honest : verdict 2 1 plain widePage {wideRow with rate := storedRate 1 1} =
    ([.bulk],false) := by decide +kernel

/-- Without the width check the page test is unsound, on a certified bank. -/
theorem open_unsound : ¬ ∀ (den : ℕ) (c : Column) (p : Page) (d : Cost.Cells),
    openRow Bank.shortC Bank.shortF den c p d = true → ∀ i < p.n, Claim den c p i :=
  fun h ↦ wide_false (h 1 plain widePage wideRow wide_open 0 (by decide +kernel))

/-! ## On every bank -/

/-- Both budgets are zero here, so no entry of the bank is used. Lane 0 has a debit and no
credit. -/
def spanPage : Page := ⟨2,put 192 [0,1],put 192 [1,0],0,put 64 [o,o],put 64 [o,o],0⟩
def spanRow : Cost.Cells := ⟨2,2^351,2^352,half*5^16,0,put 59 [32*D,32*D],[1]⟩

theorem word_zero (t : Short) (e s : ℕ) : word t e 0 s = 1 := by
  have h : raw t 0 s = 0 := by rw [raw,once_eq,once_eq,Nat.zero_mul,Nat.zero_mul]
  rw [word,h]
  change 0 >>> e + 1 = 1
  rw [Nat.zero_shiftRight]

theorem lane_zero (s w i : ℕ) : Cost.lane s w 0 i = 0 := by
  unfold Cost.lane
  change (0 >>> Nat.mul s i) % _ = 0
  rw [Nat.zero_shiftRight,Nat.zero_mod]

theorem span_open (Cs Fs : ℕ) : openRow Cs Fs 1 plain spanPage spanRow = true := by
  have w : spanRow.column.words (Cost.shortBank Cs Fs) = pack 352 (fun _ ↦ 1) 2 :=
    pack_congr fun j _ ↦ by
      change word _ 294 (Cost.lane 54 54 0 j) _ = 1
      rw [lane_zero,word_zero]
  have b : spanRow.column.bulk (Cost.shortBank Cs Fs) ⟨spanRow.credit,spanRow.debit⟩
      spanRow.miss = true := by
    rw [Column.bulk,w]
    decide +kernel
  rw [openRow,b]
  decide +kernel
theorem span_false : ¬ Claim 1 plain spanPage 0 := unpaid_debit (by decide +kernel)

/-- The same for every pair of bank words, certified or not. -/
theorem open_unsound_any (Cs Fs : ℕ) : ¬ ∀ (den : ℕ) (c : Column) (p : Page) (d : Cost.Cells),
    openRow Cs Fs den c p d = true → ∀ i < p.n, Claim den c p i :=
  fun h ↦ span_false (h 1 plain spanPage spanRow (span_open Cs Fs) 0 (by decide +kernel))

/-! ## The strengthened row -/

theorem wide_rates : 2^239 ≤ wideRow.rate ∧ 2^239 ≤ spanRow.rate := by decide +kernel

/-- It refuses both rows for every requirement, page and bank. -/
theorem wide_guarded (need Cs Fs den : ℕ) (c : Column) (p : Page) :
    guardRow need Cs Fs den c p wideRow = false ∧ guardRow need Cs Fs den c p spanRow = false :=
  ⟨Bool.eq_false_iff.mpr fun ok ↦
      Nat.not_lt_of_le wide_rates.1 (pageRow_width (guardRow_elim ok).2.2.2.2),
    Bool.eq_false_iff.mpr fun ok ↦
      Nat.not_lt_of_le wide_rates.2 (pageRow_width (guardRow_elim ok).2.2.2.2)⟩

/-- One above the largest accepted rate, in a row that is otherwise accepted. -/
theorem width_edge : verdict 1 1 plain edgePage (edgeRow (2^239)) = ([.fits],false) := by
  decide +kernel

end
end Domino.Shard.Cut.Width
