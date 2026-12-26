import Growth1324.Upper.Keys.Scan.RankTables

/-! One word carries eight blocks and the masks of those eight blocks.

Bits 0 to 175 are the eight 22-bit fields of `Growth1324.Upper.Keys.Scan.Fields`. Lane `j` has 17
more bits from `176+17*j` for use, copy and tier (8, 8 and 1 bits). For `j,s < 8`, `field w j` and `slide s w`
drop bits above 175, so every reader of the old format reads the same blocks from this word.

The tests combine bit masks, shifts, bit tests, comparisons and Boolean operations. -/
namespace Word22
open Packed (digits digits_lt)

/-- The 17 mask bits of lane `j`. -/
def tagBits (w j : Nat) : Nat := (w >>> (176+17*j)) % 2^17

theorem tag_bit {w j e : Nat} (he : e < 17) :
    (tagBits w j).testBit e = w.testBit (176+17*j+e) := by
  rw [tagBits,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,decide_eq_true he,Bool.true_and]

/-- One `land` and one equality decide that every bit of `t` is set in `u`. -/
theorem cover_iff {u t : Nat} :
    (u &&& t) = t ↔ ∀ j, t.testBit j = true → u.testBit j = true := by
  constructor
  · intro h j hj
    have e := congrArg (fun z => Nat.testBit z j) h
    simp only [Nat.testBit_and,hj,Bool.and_true] at e
    exact e
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    cases hj : t.testBit j with
    | false => exact Bool.and_false _
    | true => rw [h j hj]; rfl

/-! ### Reserve sets as bytes -/

/-- Reserves `s` to 7. -/
def hi (s : Nat) : Nat := 256 - 2^s

theorem hi_table : ∀ s, s < 8 → ∀ j, j < 8 → (hi s).testBit j = decide (s ≤ j) := by
  decide +kernel

theorem hi_bit {s j : Nat} (hs : s < 8) :
    (hi s).testBit j = true ↔ s ≤ j ∧ j < 8 := by
  by_cases hj : j < 8
  · rw [hi_table s hs j hj,decide_eq_true_eq]
    exact ⟨fun h => ⟨h,hj⟩,fun h => h.1⟩
  · have lt : hi s < 2^j := by
      have p := Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.not_lt.mp hj)
      have q := Nat.two_pow_pos s
      unfold hi
      omega
    rw [Nat.testBit_lt_two_pow lt]
    exact ⟨fun h => absurd h Bool.false_ne_true,fun h => absurd h.2 hj⟩

theorem one_bit {j : Nat} : (1 : Nat).testBit j = true ↔ j = 0 := by
  cases j with
  | zero => exact iff_of_true (by decide) rfl
  | succ j =>
    have lt : 1 < 2^(j+1) := by
      have p := Nat.two_pow_pos j
      rw [Nat.pow_succ]
      omega
    rw [Nat.testBit_lt_two_pow lt]
    exact iff_of_false Bool.false_ne_true (Nat.succ_ne_zero j)

/-- What one target block must allow. `m` is its 17-bit mask, `t` the set of reserves
that the row can enter, and `c` says that the source row is coarse. -/
def reserveOK (c : Bool) (m t : Nat) : Bool :=
  Nat.beq (m &&& t) t && (!c || (m.testBit 16 || Nat.beq ((m >>> 8) &&& t) t))

/-- The demand at one reserve, bit by bit. -/
def Allows (c : Bool) (m s : Nat) : Prop :=
  m.testBit s = true ∧ (c = true → m.testBit 16 = false → m.testBit (8+s) = true)

theorem reserveOK_iff {c : Bool} {m t : Nat} :
    reserveOK c m t = true ↔ ∀ s, t.testBit s = true → Allows c m s := by
  have copy : Nat.beq ((m >>> 8) &&& t) t = true ↔
      ∀ s, t.testBit s = true → m.testBit (8+s) = true := by
    rw [Nat.beq_eq,cover_iff]
    simp only [Nat.testBit_shiftRight]
  have side : (!c || (m.testBit 16 || Nat.beq ((m >>> 8) &&& t) t)) = true ↔
      (c = true → m.testBit 16 = false → ∀ s, t.testBit s = true → m.testBit (8+s) = true) := by
    cases c with
    | false => exact iff_of_true rfl fun h => absurd h Bool.false_ne_true
    | true =>
      cases m.testBit 16 with
      | true => exact iff_of_true rfl fun _ h => absurd h.symm Bool.false_ne_true
      | false => exact copy.trans ⟨fun h _ _ => h,fun h => h rfl rfl⟩
  rw [reserveOK,Bool.and_eq_true,Nat.beq_eq,cover_iff,side]
  exact ⟨fun h s hs => ⟨h.1 s hs,fun a b => h.2 a b s hs⟩,
    fun h => ⟨fun s hs => (h s hs).1,fun a b s hs => (h s hs).2 a b⟩⟩

/-! ### Reserve zero in lanes `s` to 7, for a row that reads a whole octet -/

/-- Bit `17*j` for each lane `j` from `s` to 7. -/
def laneBits (s : Nat) : Nat := digits 17 8 fun j => if s ≤ j then 1 else 0

theorem lane_table : ∀ s, s < 8 → ∀ i, i < 136 →
    (laneBits s).testBit i = (decide (i % 17 = 0) && decide (s ≤ i / 17)) := by
  decide +kernel

theorem lane_lt (s : Nat) : laneBits s < 2^136 := by
  have h : ∀ j, j < 8 → (if s ≤ j then 1 else 0) < 2^17 := by
    intro j _
    split <;> decide
  exact digits_lt h

theorem lane_bit {s i : Nat} (hs : s < 8) :
    (laneBits s).testBit i = true ↔ ∃ j, j < 8 ∧ s ≤ j ∧ i = 17*j := by
  by_cases hi : i < 136
  · rw [lane_table s hs i hi,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
    constructor
    · rintro ⟨a,b⟩
      exact ⟨i/17,by omega,b,by omega⟩
    · rintro ⟨j,_,_,rfl⟩
      exact ⟨by omega,by omega⟩
  · have lt : laneBits s < 2^i := Nat.lt_of_lt_of_le (lane_lt s)
      (Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp hi))
    rw [Nat.testBit_lt_two_pow lt]
    refine iff_of_false Bool.false_ne_true ?_
    rintro ⟨j,_,_,rfl⟩
    omega

/-- Test reserve zero in lanes `s` through 7 with up to three shifts, two bitwise ANDs and one bitwise OR. -/
def lanesOK (c : Bool) (g s : Nat) : Bool :=
  strict (g >>> 176) fun M => strict (laneBits s) fun E =>
    Nat.beq (M &&& E) E && (!c || Nat.beq (((M >>> 8) ||| (M >>> 16)) &&& E) E)

theorem lanesOK_iff {c : Bool} {g s : Nat} (hs : s < 8) :
    lanesOK c g s = true ↔ ∀ j, j < 8 → s ≤ j → Allows c (tagBits g j) 0 := by
  have read (j e : Nat) (he : e < 17) :
      (g >>> 176).testBit (e+17*j) = (tagBits g j).testBit e := by
    rw [Nat.testBit_shiftRight,tag_bit he]
    exact congrArg g.testBit (by omega)
  have use : Nat.beq ((g >>> 176) &&& laneBits s) (laneBits s) = true ↔
      ∀ j, j < 8 → s ≤ j → (tagBits g j).testBit 0 = true := by
    rw [Nat.beq_eq,cover_iff]
    constructor
    · intro h j hj le
      have x := h (17*j) ((lane_bit hs).mpr ⟨j,hj,le,rfl⟩)
      rw [← Nat.zero_add (17*j),read j 0 (by decide)] at x
      exact x
    · intro h i hi
      obtain ⟨j,hj,le,rfl⟩ := (lane_bit hs).mp hi
      rw [← Nat.zero_add (17*j),read j 0 (by decide)]
      exact h j hj le
  have both (j : Nat) :
      (((g >>> 176) >>> 8) ||| ((g >>> 176) >>> 16)).testBit (17*j) =
        ((tagBits g j).testBit 8 || (tagBits g j).testBit 16) := by
    rw [Nat.testBit_or,Nat.testBit_shiftRight (g >>> 176),
      Nat.testBit_shiftRight (g >>> 176),read j 8 (by decide),read j 16 (by decide)]
  have copy : Nat.beq ((((g >>> 176) >>> 8) ||| ((g >>> 176) >>> 16)) &&& laneBits s)
      (laneBits s) = true ↔ ∀ j, j < 8 → s ≤ j →
        ((tagBits g j).testBit 8 || (tagBits g j).testBit 16) = true := by
    rw [Nat.beq_eq,cover_iff]
    constructor
    · intro h j hj le
      have x := h (17*j) ((lane_bit hs).mpr ⟨j,hj,le,rfl⟩)
      rw [both] at x
      exact x
    · intro h i hi
      obtain ⟨j,hj,le,rfl⟩ := (lane_bit hs).mp hi
      rw [both]
      exact h j hj le
  simp only [lanesOK,strict_eq,Bool.and_eq_true]
  rw [use]
  cases c with
  | false =>
    constructor
    · intro h j hj le
      exact ⟨h.1 j hj le,fun a => absurd a Bool.false_ne_true⟩
    · intro h
      exact ⟨fun j hj le => (h j hj le).1,rfl⟩
  | true =>
    rw [Bool.not_true,Bool.false_or,copy]
    constructor
    · intro h j hj le
      refine ⟨h.1 j hj le,fun _ fine => ?_⟩
      have x := h.2 j hj le
      rw [fine,Bool.or_false] at x
      exact x
    · intro h
      refine ⟨fun j hj le => (h j hj le).1,fun j hj le => ?_⟩
      cases e : (tagBits g j).testBit 16 with
      | true => exact Bool.or_true _
      | false =>
        rw [Bool.or_false]
        exact (h j hj le).2 rfl e

/-! ### A row word: 176 bits of row, 17 bits of mask, then the owner rank -/

/-- One equality decides the row and its mask together. -/
theorem pair_iff {w x m : Nat} (hx : x < 2^176) :
    w % 2^193 = x + 2^176*m ↔ w % 2^176 = x ∧ tagBits w 0 = m := by
  have split : w % 2^193 = w % 2^176 + 2^176 * (w / 2^176 % 2^17) := by
    have h := Nat.mod_mul (a := 2^176) (b := 2^17) (x := w)
    rw [← Nat.pow_add] at h
    exact h
  have tag : tagBits w 0 = w / 2^176 % 2^17 := by
    rw [tagBits,Nat.mul_zero,Nat.add_zero,Nat.shiftRight_eq_div_pow]
  have lt : w % 2^176 < 2^176 := Nat.mod_lt _ (Nat.two_pow_pos 176)
  rw [split,tag]
  constructor
  · intro h
    have a := congrArg (· % 2^176) h
    have b := congrArg (· / 2^176) h
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt hx] at a
    simp only [Nat.add_mul_div_left _ _ (Nat.two_pow_pos 176),Nat.div_eq_of_lt lt,
      Nat.div_eq_of_lt hx,Nat.zero_add] at b
    exact ⟨a,b⟩
  · rintro ⟨rfl,rfl⟩
    rfl

end Word22
