module

public import Growth1324.Lower.Finite.Prices.Chart.Store.SharedChart
public import Growth1324.Lower.Finite.Sites.Packing.PackedArithmetic

/-! # A chart row as one number

`rowWord i` joins the 40 stored words of row `i`. `get_total` says that its lane `j` is the total that `shared` returns at
row `i < 3321` and column `j < 2498`, including row zero, which the grid reads through the column-zero table.

All records are present (`Growth1324.Lower.Finite.Prices.Chart.Store.SharedChart`). Three checks establish four facts, namely that
each word has at most 12,288 bits, the first cell of a row is the one in the table of first cells, row 0 is column 0 read
along the axis, and nothing is stored behind the last column.
-/
@[expose] public section
set_option autoImplicit false

namespace Domino.Checker.Direct.Chart.Bank

/-- All stored words are below `m`. -/
noncomputable def words_below (m : Nat) (t : Bank) : Bool :=
  Bank.rec (motive := fun _ ↦ Bool) (fun _ w ↦ Nat.blt w m) (fun _ _ _ l r ↦ l && r) t

theorem find_words_below {m : ℕ} {t : Bank} (h : t.words_below m = true) {i w : ℕ} (e : t.find i = some w) : w < m := by
  induction t with
  | slot k x =>
    change (bif Nat.beq k i then some x else none) = some w at e
    cases c : Nat.beq k i with
    | false =>
      rw [c,Bool.cond_false] at e
      exact absurd e (by simp)
    | true =>
      rw [c,Bool.cond_true,Option.some.injEq] at e
      exact e ▸ Nat.blt_eq.mp h
  | fork p l r left right =>
    have both : l.words_below m = true ∧ r.words_below m = true :=Bool.and_eq_true_iff.mp h
    change (bif Nat.ble i p then l.find i else r.find i) = some w at e
    cases c : Nat.ble i p with
    | false => rw [c,Bool.cond_false] at e; exact right both.2 e
    | true => rw [c,Bool.cond_true] at e; exact left both.1 e

end Domino.Checker.Direct.Chart.Bank

namespace Domino.Motif.TreeChart
open Checker.Direct.Chart
open Checker.Direct.Chart.Grid (every_iff)
open Growth1324.Lower
open Bind.Rule.Lanes (pack lane pack_lt lane_pack)

/-! ## Joining words -/

/-- The words `f 0, …, f (n-1)` of `w` bits below `s`, joined from the top. -/
def glue (w : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, s => s
  | k+1, s => atNat (Nat.add (Nat.mul s (Nat.pow 2 w)) (f k)) (glue w f k)

theorem pack_succ (w : ℕ) (f : ℕ → ℕ) (n : ℕ) : pack w (n+1) f = pack w n f+2^(w*n)*f n := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,ih,pack,show w*(n+1) = w+w*n by ring,pow_add]
    ring

theorem glue_eq (w : ℕ) (f : ℕ → ℕ) (n s : ℕ) : glue w f n s = pack w n f+2^(w*n)*s := by
  induction n generalizing s with
  | zero => simp [glue,pack]
  | succ n ih =>
    rw [glue,atNat_eq,ih,pack_succ,show w*(n+1) = w+w*n by ring,pow_add]
    change _+_*(s*2^w+f n) = _
    ring

/-- Nothing is left of a short number behind its end. -/
theorem cut_off {x w n m : ℕ} (h : x < 2^(w*n)) (le : w*n ≤ m) : x / 2^m = 0 :=
  Nat.div_eq_of_lt (h.trans_le (Nat.pow_le_pow_right Nat.two_pos le))

/-- A short word on top of `w*n` bits. -/
theorem join_lt {a b w n m : ℕ} (ha : a < 2^(w*n)) (hb : b < 2^m) : a+2^(w*n)*b < 2^(w*n+m) := by
  rw [pow_add]
  calc _ < 2^(w*n)+2^(w*n)*b := Nat.add_lt_add_right ha _
    _ = 2^(w*n)*(b+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hb

/-- Chart row `i`, 192 bits for each column. -/
noncomputable def rowWord (i : ℕ) : ℕ :=
  atNat (Nat.mul i 40) fun b ↦ glue 12288 (fun k ↦ Data.Chart.Cells.all.get (Nat.add b k)) 40 0

theorem rowWord_eq (i : ℕ) : rowWord i = pack 12288 40 fun k ↦ Data.Chart.Cells.all.get (i*40+k) := by
  rw [rowWord,atNat_eq,glue_eq,Nat.mul_zero,Nat.add_zero]
  rfl

/-! ## Three checks of the tables -/

theorem cells_small : Data.Chart.Cells.all.words_below (2^12288) = true := by decide +kernel

/-- The first cell of each row stands in both tables, and the last word of each row has two columns. -/
theorem edges : (every 3321 fun i ↦ atNat i fun i ↦
    Nat.beq (Nat.mod (Data.Chart.Zero.get i) (2^192)) (Nat.mod (Data.Chart.Cells.all.get (Nat.mul i 40)) (2^192)) &&
      Nat.blt (Data.Chart.Cells.all.get (Nat.add (Nat.mul i 40) 39)) (2^384)) = true := by decide +kernel

/-- Row 0 is column 0 along the axis. -/
theorem zero_row : (every 2498 fun j ↦ atNat j fun j ↦
    Nat.beq (Nat.mod (Nat.div (rowWord 0) (2^(192*j))) (2^192)) (Nat.mod (Data.Chart.Zero.get (shared.axis j)) (2^192))) = true := by
  decide +kernel

theorem cell_word {i k : ℕ} (hi : i < 3321) (hk : k < 40) : Data.Chart.Cells.all.get (i*40+k) < 2^12288 := by
  obtain ⟨w,h⟩ := Bank.run_find cells_run (by decide) (i*40+k) (Nat.zero_le _) (by omega)
  rw [Bank.get,h,Option.getD_some]
  exact Bank.find_words_below cells_small h

/-! ## The totals of the store -/

theorem word_digit {i : ℕ} (hi : i < 3321) (k : ℕ) :
    own.word i k = rowWord i / 2^(192*64*k) % 2^(192*64) := by
  change (bif Nat.blt k 40 then Data.Chart.Cells.all.get (i*40+k) else 0) = _
  rw [rowWord_eq,show 192*64 = 12288 from rfl]
  rcases Nat.lt_or_ge k 40 with hk|hk
  · rw [Nat.blt_eq.mpr hk,Bool.cond_true]
    exact (lane_pack (w := 12288) (fun k hk ↦ cell_word hi hk) hk).symm
  have big := pack_lt (w := 12288) (n := 40) (f := fun k ↦ Data.Chart.Cells.all.get (i*40+k)) fun k hk ↦ cell_word hi hk
  have off : Nat.blt k 40 = false := by
    rw [← Bool.not_eq_true,Nat.blt_eq]
    omega
  rw [off,Bool.cond_false,cut_off (m := 12288*k) big (Nat.mul_le_mul_left _ hk),Nat.zero_mod]

theorem edge {i : ℕ} (hi : i < 3321) : Data.Chart.Zero.get i % 2^192 = Data.Chart.Cells.all.get (i*40) % 2^192 ∧
    Data.Chart.Cells.all.get (i*40+39) < 2^384 := by
  have h := every_iff.mp edges i hi
  rw [atNat_eq,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq] at h
  exact h

/-- **Lane `j` of the word is the stored total**, for every column. -/
theorem row_total {i : ℕ} (hi : i < 3321) (j : ℕ) : wide 192 (rowWord i) j = own.total i j := by
  have cutting := box_cut (n := 64) (b := 192) (row := rowWord i) (part := own.word i) (by decide) le_rfl (word_digit hi) j
  rcases Nat.eq_zero_or_pos j with rfl|pos
  · rw [wide_eq,Nat.zero_mul,pow_zero,Nat.div_one]
    change _ = box (Data.Chart.Zero.get i)
    apply box_low
    have d := word_digit hi 0
    rw [Nat.mul_zero,pow_zero,Nat.div_one] at d
    have e : own.word i 0 = Data.Chart.Cells.all.get (i*40) := rfl
    rw [(edge hi).1,← e,d,Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by decide))]
  · rw [← cutting,Store.total,beq_off (Nat.ne_of_gt pos),Bool.cond_false]
    rfl

/-- Nothing is stored behind the last column. -/
theorem row_lt {i : ℕ} (hi : i < 3321) : rowWord i < 2^(192*2498) := by
  rw [rowWord_eq,pack_succ]
  have a := pack_lt (w := 12288) (n := 39) (f := fun k ↦ Data.Chart.Cells.all.get (i*40+k)) fun k hk ↦
    cell_word hi (by omega)
  have h := join_lt a (edge hi).2
  rwa [show 12288*39+384 = 192*2498 from rfl] at h

/-! ## The totals of the grid -/

theorem data_total (s : Store) (row : ℕ → Line) (i j : ℕ) : (s.data row i j).total = s.total i j := by
  unfold Store.data
  rw [atNat_eq]
  cases Nat.beq i 0 <;> rfl

theorem axis_total {j : ℕ} (hj : j < 2498) :
    own.total (shared.axis j) 0 = own.total 0 j := by
  have h := every_iff.mp zero_row j hj
  rw [atNat_eq,Nat.beq_eq] at h
  rw [← row_total (by decide : 0 < 3321) j,wide_eq]
  change box (Data.Chart.Zero.get (shared.axis j)) = _
  apply box_low
  rw [Nat.mul_comm j 192]
  exact h.symm

/-- **The total that the chart returns is a lane of the word of its row.** -/
theorem get_total {i j : ℕ} (hi : i < 3321) (hj : j < 2498) :
    (shared.get i j).total = wide 192 (rowWord i) j := by
  rw [row_total hi]
  unfold Grid.get
  rcases Nat.eq_zero_or_pos i with rfl|pos
  · rw [ite_eq_left (by rfl)]
    change (own.data table.row (shared.axis j) 0).total = _
    rw [data_total,axis_total hj]
  · rw [ite_eq_right (by simpa using Nat.ne_of_gt pos)]
    exact data_total own table.row i j

end Domino.Motif.TreeChart
