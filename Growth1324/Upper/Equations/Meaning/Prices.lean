module

public import Growth1324.Upper.Equations.Meaning.PartialSums

@[expose] public section

/-! # What the masks for the prices do

`prices.copies` and `prices.network` bring to each forest the value of the forest without its last vertex, and
`prices.digits` holds the binary digits of the price at the state before the last opening. The kernel tests both against
the table of the forests, the moves again by one run on the field numbers. `pay_eq` says that `pay` multiplies each field
by its price. -/

open Finset

namespace Growth1324.Upper

variable {a : ℕ}

/-- The place of the forest without its last vertex, counted from 1. -/
def trimAt (r : Row) : ℕ := cond (Nat.beq r.size 0) 0 (Nat.succ r.trim.1)

/-- The price at the state before the last opening. The empty forest has none. -/
def priceAt (price : ℕ → ℕ) (r : Row) : ℕ := cond (Nat.beq r.size 0) 0 (price (walk 1 r.path))

/-- The mask of the nonempty forests. -/
def filledAt (r : Row) : ℕ := cond (Nat.beq r.size 0) 0 18446744073709551615

/-- The number with the binary digits `ds`, from the digit k on, in every field. -/
def digitSum (n : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | d :: r, k => Nat.add (Nat.shiftLeft (Nat.land d (Table.repeated n 1)) k) (digitSum n r (Nat.succ k))

/-- The test of the masks for the prices. -/
def pricesOK (P : Table.PriceData) (K a : ℕ) (price : ℕ → ℕ) : Bool :=
  and (and (and (P.copies.all (copyOK (2 ^ K))) (P.network.all (swapOK (2 ^ K))))
      (tableIs a (2 ^ K) trimAt (Table.route P.network (Table.stretch P.copies (counting K)))))
    (and (and (tableIs a 18446744073709551615 filledAt P.nonempty) (Nat.ble P.digits.length 64))
      (and (P.digits.all (halfOK (count a))) (tableIs a 67108864 (priceAt price) (digitSum (count a) P.digits 0))))

theorem size_beq (F : Domino.Forest) : Nat.beq (rowOf F).size 0 = decide (F = .nil) := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_eq]
  constructor
  · intro h
    exact trees_eq_zero.1 (Nat.le_zero.1 ((trees_le_size F).trans h.le))
  · rintro rfl
    rfl

theorem trimAt_eq (F : Domino.Forest) : trimAt (rowOf F) = if F = .nil then 0 else place (trim F) + 1 := by
  rw [trimAt, size_beq]
  by_cases h : F = .nil
  · rw [decide_eq_true h, ite_eq_left h]
    rfl
  · rw [decide_eq_false h, ite_eq_right h]
    rfl

theorem priceAt_eq (price : ℕ → ℕ) (F : Domino.Forest) :
    priceAt price (rowOf F) = if F = .nil then 0 else price (before 1 F).val := by
  rw [priceAt, size_beq, before_eq_walk]
  by_cases h : F = .nil
  · rw [decide_eq_true h, ite_eq_left h]
    rfl
  · rw [decide_eq_false h, ite_eq_right h]
    rfl

theorem filledAt_eq (F : Domino.Forest) : filledAt (rowOf F) = if F ≠ .nil then 2 ^ 64 - 1 else 0 := by
  rw [filledAt, size_beq]
  by_cases h : F = .nil
  · rw [decide_eq_true h, ite_eq_right (not_not_intro h)]
    rfl
  · rw [decide_eq_false h, ite_eq_left h]
    rfl

/-- The values of the forests without the last vertex. -/
theorem trim_run {P : Table.PriceData} {K : ℕ} {price : ℕ → ℕ} (hK : K < 100) (ha : a ≤ 10) (hn : first a 0 ≤ 2 ^ K)
    (test : pricesOK P K a price = true) {f : Domino.Forest → ℕ} (hf : ∀ F, size F < a → f F < 2 ^ 64) :
    Table.route P.network (Table.stretch P.copies (long a f)) &&& P.nonempty =
      long a fun F => if F ≠ .nil then f (trim F) else 0 := by
  simp only [pricesOK, Bool.and_eq_true] at test
  obtain ⟨⟨⟨copies, net⟩, run⟩, ⟨filled, _⟩, _⟩ := test
  have big : ∀ F, size F < a → f F < 2 ^ 128 := fun F hF => (hf F hF).trans (by norm_num)
  have sub : ∀ F, size F < a → size (trim F) < a := fun F hF => by rw [size_trim]; omega
  have moved : Table.route P.network (Table.stretch P.copies (long a f)) =
      long a fun F => if F = .nil then 0 else f (trim F) := by
    rw [long, ← fields_padded hn]
    refine (((stretch_moving copies).comp (route_moving net)).table hK ha hn run fun k _ =>
      padded_lt (Nat.two_pow_pos _) (fun k hk => big _ (size_forestAt.2 hk)) k).trans (long_congr fun F hF => ?_)
    rw [trimAt_eq]
    by_cases h : F = .nil
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left rfl]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel, padded,
        ite_eq_left (place_lt.2 (sub F hF)), forestAt_place]
  have mask : P.nonempty = long a fun F => if F ≠ .nil then 2 ^ 64 - 1 else 0 :=
    (tableIs_spec ha filled).1.trans (long_congr fun F _ => filledAt_eq F)
  rw [moved, mask, long_marked fun F hF => by split; exacts [Nat.two_pow_pos _, big _ (sub F hF)]]
  refine long_congr fun F hF => ?_
  by_cases h : F = .nil
  · rw [ite_eq_right (not_not_intro h), ite_eq_right (not_not_intro h)]
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_right h, Nat.mod_eq_of_lt (hf _ (sub F hF))]

theorem nonempty_eq {P : Table.PriceData} {K : ℕ} {price : ℕ → ℕ} (ha : a ≤ 10) (test : pricesOK P K a price = true) :
    P.nonempty = long a fun F => if F ≠ .nil then 2 ^ 64 - 1 else 0 := by
  simp only [pricesOK, Bool.and_eq_true] at test
  exact (tableIs_spec ha test.2.1.1).1.trans (long_congr fun F _ => filledAt_eq F)

/-! ## Multiplication by the prices -/

/-- One digit: a mask of 64 bits marks the fields where the digit is 1. -/
theorem half_digit {M : ℕ} (h : halfOK (first a 0) M = true) : ∃ w : Domino.Forest → ℕ, (∀ F, w F ≤ 1) ∧
    M &&& Table.repeated (first a 0) 1 = long a w ∧ ∀ f : Domino.Forest → ℕ, (∀ F, size F < a → f F < 2 ^ 128) →
      long a f &&& M = long a fun F => f F % 2 ^ 64 * w F := by
  classical
  let P : ℕ → Prop := fun k => M / 2 ^ (128 * k) % 2 = 1
  refine ⟨fun F => if P (place F) then 1 else 0, fun F => by dsimp only; split <;> omega, ?_, fun f hf => ?_⟩
  · rw [repeated_ones, and_ones (by norm_num)]
    refine fields_congr fun k _ => ?_
    simp only [place_forestAt, P]
    rcases Nat.mod_two_eq_zero_or_one (M / 2 ^ (128 * k)) with e | e <;> simp [e]
  · rw [and_half h, long_low hf, widen_full, long, and_full _ fun k _ =>
      (Nat.mod_lt _ (Nat.two_pow_pos 64)).trans (by norm_num)]
    refine fields_congr fun k _ => ?_
    simp only [place_forestAt, P]
    split <;> simp

theorem pay_digits {ds : List ℕ} (h : ds.all (halfOK (first a 0)) = true) (k : ℕ) : ∃ w : Domino.Forest → ℕ,
    (∀ F, w F + 2 ^ k ≤ 2 ^ (k + ds.length)) ∧ digitSum (first a 0) ds k = long a w ∧
      ∀ f : Domino.Forest → ℕ, (∀ F, size F < a → f F < 2 ^ 128) → ∀ v,
        Table.pay (long a f) ds k v = v + long a fun F => f F % 2 ^ 64 * w F := by
  induction ds generalizing k with
  | nil =>
    have zero : long a (fun _ => 0) = 0 := fields_zero 128 _
    refine ⟨fun _ => 0, fun _ => (Nat.zero_add _).le, zero.symm, fun f _ v => ?_⟩
    simp only [Nat.mul_zero, zero]
    rfl
  | cons d ds ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨w, hw, sum, paid⟩ := ih h.2 (k + 1)
    obtain ⟨b, hb, digit, part⟩ := half_digit h.1
    refine ⟨fun F => 2 ^ k * b F + w F, fun F => ?_, ?_, fun f hf v => ?_⟩
    · have one := hw F
      have two := Nat.mul_le_mul_left (2 ^ k) (hb F)
      rw [pow_succ] at one
      rw [List.length_cons, show k + (ds.length + 1) = k + 1 + ds.length by omega]
      beta_reduce
      omega
    · change (d &&& Table.repeated (first a 0) 1) <<< k + digitSum (first a 0) ds (k + 1) = _
      rw [digit, sum, Nat.shiftLeft_eq, Nat.mul_comm, long_mul, long_add]
    · have step : Table.pay (long a f) (d :: ds) k v =
          Table.pay (long a f) ds (k + 1) (v + (long a f &&& d) <<< k) := rfl
      rw [step, paid f hf, part f hf, Nat.shiftLeft_eq, Nat.mul_comm _ (2 ^ k), long_mul, Nat.add_assoc, long_add]
      refine congrArg (v + ·) (long_congr fun F _ => ?_)
      ring

/-- **`pay` multiplies the value of each nonempty forest by the price at the state before its last opening.** -/
theorem pay_eq {P : Table.PriceData} {K : ℕ} {price : ℕ → ℕ} (h1 : 1 ≤ a) (ha : a ≤ 10)
    (test : pricesOK P K a price = true) {f : Domino.Forest → ℕ} (hf : ∀ F, size F < a → f F < 2 ^ 64) :
    (Table.pay (long a f) P.digits 0 0 =
      long a fun F => f F * if F = .nil then 0 else price (before 1 F).val) := by
  simp only [pricesOK, Bool.and_eq_true, ← count_eq h1 ha] at test
  obtain ⟨_, ⟨_, len⟩, digits, run⟩ := test
  obtain ⟨w, hw, sum, paid⟩ := pay_digits digits 0
  obtain ⟨eq, le⟩ := tableIs_spec ha run
  have len : P.digits.length ≤ 64 := Nat.le_of_ble_eq_true len
  have small : ∀ F, w F < 2 ^ 128 := fun F =>
    calc w F < w F + 2 ^ 0 := by omega
      _ ≤ 2 ^ (0 + P.digits.length) := hw F
      _ ≤ 2 ^ 128 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have same := long_inj (a := a) (f := w) (fun F _ => small F) (fun F hF => (le F hF).trans_lt (by norm_num))
    (sum.symm.trans eq)
  rw [paid f fun F hF => (hf F hF).trans (by norm_num), Nat.zero_add]
  refine long_congr fun F hF => ?_
  rw [Nat.mod_eq_of_lt (hf F hF), same F hF, priceAt_eq]

end Growth1324.Upper
