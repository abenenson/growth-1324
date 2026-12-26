import Growth1324.Upper.Data.Sites.Fine.CloseTables
import Growth1324.Upper.Data.Sites.Coarse.CloseTables

/-! No record of the two stored close matrices is blank, the interior included.

An absent or blank record of 128 bits reads as 0. Two other tests do not see one in the middle:
`PacketJoin.close_here` looks at the header count and the leaf, and `Tables.fineClose_full` at the
two ends of the number. -/
namespace ClosePresence

/-- For n ≤ 2^d, test that the first n fields of s bits are nonzero by splitting at powers of two. -/
def filled (s : Nat) : Nat → Nat → Nat → Bool
  | 0, n, v => Nat.beq n 0 || !Nat.beq (v % 2^s) 0
  | d+1, n, v => bif Nat.ble n (2^d) then filled s d n v
      else filled s d (2^d) (v % 2^(s*2^d)) && filled s d (n-2^d) (v >>> (s*2^d))

theorem filled_sound (s : Nat) : ∀ d n v, n ≤ 2^d → filled s d n v = true →
    ∀ i, i < n → (v >>> (s*i)) % 2^s ≠ 0 := by
  intro d
  induction d with
  | zero =>
    intro n v hn h i hi
    have hn1 : n = 1 := by rw [Nat.pow_zero] at hn; omega
    have hi0 : i = 0 := by omega
    subst hn1
    subst hi0
    intro zero
    rw [Nat.mul_zero,Nat.shiftRight_zero] at zero
    rw [filled,zero] at h
    exact absurd h (by decide)
  | succ d ih =>
    intro n v hn h i hi
    rw [filled] at h
    cases hb : Nat.ble n (2^d) with
    | true =>
      rw [hb,Bool.cond_true] at h
      exact ih n v (Nat.le_of_ble_eq_true hb) h i hi
    | false =>
      rw [hb,Bool.cond_false,Bool.and_eq_true] at h
      by_cases low : i < 2^d
      · have g := ih (2^d) _ (Nat.le_refl _) h.1 i low
        have fit : s*i+s ≤ s*2^d := by
          have := Nat.mul_le_mul_left s (Nat.succ_le_of_lt low)
          rwa [Nat.mul_succ] at this
        have same : (v % 2^(s*2^d)) >>> (s*i) % 2^s = v >>> (s*i) % 2^s := by
          apply Nat.eq_of_testBit_eq
          intro b
          simp only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
          by_cases hs : b < s
          · have inside : s*i+b < s*2^d := by omega
            simp only [hs,inside,decide_true,Bool.true_and]
          · simp only [hs,decide_false,Bool.false_and]
        rwa [same] at g
      · have two : 2^(d+1) = 2^d+2^d := by rw [Nat.pow_succ,Nat.mul_two]
        have g := ih (n-2^d) _ (by omega) h.2 (i-2^d) (by omega)
        rwa [← Nat.shiftRight_add,← Nat.mul_add,Nat.add_sub_cancel' (by omega)] at g

theorem fine_filled : filled 128 15 27840 Tables.fineClosePart0 = true := by decide +kernel
theorem coarse_filled : filled 128 13 7360 Tables.coarseClosePart0 = true := by decide +kernel

/-- **Every one of the 27,840 fine records is stored.** -/
theorem fine_records : ∀ i, i < 27840 → (Tables.fineClosePart0 >>> (128*i)) % 2^128 ≠ 0 :=
  filled_sound 128 15 27840 _ (by decide) fine_filled

/-- **Every one of the 7,360 coarse records is stored.** -/
theorem coarse_records : ∀ i, i < 7360 → (Tables.coarseClosePart0 >>> (128*i)) % 2^128 ≠ 0 :=
  filled_sound 128 13 7360 _ (by decide) coarse_filled

/-- The test sees a blank record in the interior: record 13,920 set to zero is refused. -/
theorem fine_blank_refused : filled 128 15 27840 (Tables.fineClosePart0 -
    ((Tables.fineClosePart0 >>> (128*13920)) % 2^128) <<< (128*13920)) = false := by decide +kernel
theorem coarse_blank_refused : filled 128 13 7360 (Tables.coarseClosePart0 -
    ((Tables.coarseClosePart0 >>> (128*3680)) % 2^128) <<< (128*3680)) = false := by decide +kernel

/-- One record more than the header counts is refused. -/
theorem one_more_refused : filled 128 15 27841 Tables.fineClosePart0 = false ∧
    filled 128 13 7361 Tables.coarseClosePart0 = false := by
  constructor <;> decide +kernel

end ClosePresence
