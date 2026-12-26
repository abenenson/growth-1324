module

public import Growth1324.Lower.Finite.Pages.Shards.PageTest
public import Growth1324.Lower.Finite.Pages.ExponentialWords
public import Tests.Lower.Prices.ControlBank
public import Tests.Lower.Prices.RefusedTies

/-! # Pages, stored rows and the list of failed checks

`faults` names every check of `guardRow` that fails, so that a control can show which one
refuses. The pages are synthetic. No stored row of a table is used.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Shard.Cut.Rows
open Domino.Matched Domino.Tier
noncomputable section

/-! ## Which check fails -/

/-- The checks of `guardRow` in order. The last eight belong to `pageRow`. -/
inductive Part
  | need | size | range | tied | len | fits | credit | debit | bulk | den | rate | lanes
  deriving DecidableEq

def note (ok : Bool) (part : Part) (rest : List Part) : List Part :=
  bif ok then rest else part::rest

theorem note_nil {ok : Bool} {part : Part} {rest : List Part} :
    note ok part rest = [] ↔ ok = true ∧ rest = [] := by
  cases ok <;> simp [note]

def faults (need Cs Fs den : ℕ) (c : Column) (p : Page) (d : Cost.Cells) : List Part :=
  note (Nat.ble 1 need) .need <| note (Nat.beq p.n need) .size <| note (rangeOk c p) .range <|
  note (tiedOk den c p d) .tied <| note (Nat.beq d.n p.n) .len <| note (Cost.fitsOk d) .fits <|
  note (Nat.beq d.credit (pack 352 d.column.credit d.n)) .credit <|
  note (Nat.beq d.debit (pack 352 d.column.debit d.n)) .debit <|
  note (d.column.bulk (Cost.shortBank Cs Fs) ⟨d.credit,d.debit⟩ d.miss) .bulk <|
  note (Nat.ble 1 den) .den <| note (Nat.ble (rowRate c.budget den*D) (cut*d.rate)) .rate <|
  note (every p.n fun j ↦ (!d.miss.contains j && tied (cellOf d j) (ofPage den c p j)) ||
    alone (rowRate c.budget den) (ofPage den c p j)) .lanes []

/-- The list is empty exactly when the guarded row is accepted. No check is left out. -/
theorem faults_nil {need Cs Fs den : ℕ} {c : Column} {p : Page} {d : Cost.Cells} :
    faults need Cs Fs den c p d = [] ↔ guardRow need Cs Fs den c p d = true := by
  simp only [faults,note_nil,guardRow,pageRow,pageTies,ties,Bool.and_eq_true,and_true]

/-- The failed checks, then the answer of `pageRow`, on the certified bank. -/
def verdict (need den : ℕ) (c : Column) (p : Page) (d : Cost.Cells) : List Part × Bool :=
  (faults need Bank.shortC Bank.shortF den c p d,pageRow Bank.shortC Bank.shortF den c p d)

/-! ## False claims over the reals -/

/-- `exp x ≥ 1 + x` is enough for the lanes at real scale. -/
theorem unpaid_line {r q s : ℕ} {z : ℤ} (h : (s:ℤ) < r*((D:ℤ)+z)+q) : ¬ Paid r q s z := fun p ↦ by
  unfold Paid at p
  have e := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((z:ℝ)/D))
    (mul_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg D) : (0:ℝ) ≤ (r:ℝ)*D)
  have k : (r:ℝ)*D*((z:ℝ)/D+1) = r*((D:ℝ)+z) := by
    rw [mul_assoc,mul_add,mul_one,← mul_div_assoc,mul_div_cancel_left₀ _ D_pos.ne',add_comm]
  have c : (s:ℝ) < r*((D:ℝ)+z)+q := by exact_mod_cast h
  rw [k] at e
  linarith

/-- A positive cost against no net supply, at any score. -/
theorem unpaid_rate {r q s : ℕ} {z : ℤ} (hr : 0 < r) (h : s ≤ q) : ¬ Paid r q s z := fun p ↦ by
  unfold Paid at p
  have a : (0:ℝ) < (r:ℝ)*D*Real.exp ((z:ℝ)/D) :=
    mul_pos (mul_pos (Nat.cast_pos.mpr hr) D_pos) (Real.exp_pos _)
  have b : (s:ℝ) ≤ q := Nat.cast_le.mpr h
  linarith

/-- A debit above the credit, at any rate and score. -/
theorem unpaid_debit {r q s : ℕ} {z : ℤ} (h : s < q) : ¬ Paid r q s z := fun p ↦ by
  unfold Paid at p
  have a : (0:ℝ) ≤ (r:ℝ)*D*Real.exp ((z:ℝ)/D) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg D)) (Real.exp_pos _).le
  have b : (s:ℝ) < q := Nat.cast_lt.mpr h
  linarith

/-- The claim of lane `i` of a page. -/
def Claim (den : ℕ) (c : Column) (p : Page) (i : ℕ) : Prop :=
  Paid (p.rate den c i) (p.debit i) (p.credit den c i) (p.score c i)

/-! ## Honest rows -/

def put (w : ℕ) (l : List ℕ) : ℕ := pack w (fun j ↦ l.getD j 0) l.length

/-- Cap the budget and the encoded score at their largest stored values. Scores below −32 units
encode as zero. The caller supplies the list of exceptions. -/
def honest (den : ℕ) (c : Column) (p : Page) (miss : List ℕ) : Cost.Cells where
  n := p.n
  rate := storedRate c.budget den
  credit := pack 352 (fun j ↦ p.credit den c j/cut) p.n
  debit := pack 352 (fun j ↦ storedDebit (field p.minus 192 j)) p.n
  budget := pack 54 (fun j ↦ min (field p.budget 64 j) (2^54-1)) p.n
  score := pack 59 (fun j ↦ min (Cut.seat (p.score c j)) (2^59-1)) p.n
  miss := miss

/-! ## Pages at real scale -/

/-- Coordinate zero. -/
def o : ℕ := 9223372036854775808

def den : ℕ := Refuse.den

/-- A fixed budget of `k` hundredths. One tick of a partner is worth `10^-8`. -/
def col (k : ℕ) : Column := ⟨k*10^14,10^8,0,10^32,[]⟩

/-- Budgets 0.35, 0.36, 0.35 and 2, scores 0, 0.1, 0 and −3, a debit of 0.0025 in lane 2 and a
single sum worth 0.02 in lane 1. The budget of lane 3 does not fit, so that lane is listed. -/
def good : Page :=
  ⟨4,put 192 [Refuse.plus,Refuse.plus,Refuse.plus,Refuse.plus],
    put 192 [0,0,25*10^12*Axes.S*den,0],
    put 64 [35*10^14,36*10^14,35*10^14,2*10^16],put 64 [o,o+10^7,o,o-3*10^8],put 64 [o,o,o,o],
    put 128 [0,2*10^30,0,0]⟩

def goodRow (k : ℕ) : Cost.Cells := honest den (col k) good [3]

/-- One lane against the credit 0.1251. -/
def lone (q b x : ℕ) : Page := ⟨1,Refuse.plus,q,b,x,o,0⟩

/-! ## Pages at unit scale, where the edges are exact -/

/-- Fixed budget one and first coordinate one. -/
def plain : Column := ⟨1,1,0,0,[]⟩

/-- One lane with score `x - 2^63`. -/
def seatPage (x : ℕ) : Page := ⟨1,2^100,0,1,x,o,0⟩

end
end Domino.Shard.Cut.Rows
