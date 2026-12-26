import Growth1324.Upper.Check.Contours.Close.ProductionBanks

/-! Every digit of the feature bank is at most `2^43`. One mask for each of the three parts.
This is proved once and serves all contour chunks. -/
namespace RealWalk
open Packed Word22

/-- One 1 in each of `n` lanes of 44 bits. -/
def lanes (n : ℕ) : ℕ := (2^(44*n)-1)/(2^44-1)

def flat (w n : ℕ) : Bool := Nat.beq ((w % 2^(44*n)) &&& (2^43 * lanes n)) 0

theorem lanes_eq (n : ℕ) : lanes n = digits 44 n fun _ => 1 := by
  have e : digits 44 n (fun _ => 1) * (2^44-1) = 2^(44*n)-1 :=
    (Fused.geometric 44 1 n).trans (Nat.mul_one _)
  rw [lanes,← e,Nat.mul_div_cancel _ (by decide)]

theorem flat_read {w n j : ℕ} (h : flat w n = true) (hj : j < n) :
    (w >>> (44*j)) % 2^44 ≤ 2^43 := by
  have z := Nat.eq_of_beq_eq_true h
  have small : ∀ i, i < n → w / 2^(44*i) % 2^44 < 2^44 := fun _ _ => Nat.mod_lt _ (by decide)
  have bit : ∀ i, i < n → 2^43 < 2^44 := fun _ _ => by decide
  rw [lanes_eq,← digits_const,← digits_fields,digits_and small bit,
    ← CloseRule.digits_zero 44 n] at z
  have a := (digits_inj (fun i hi => Nat.lt_of_le_of_lt Nat.and_le_left (small i hi))
    (fun _ _ => by decide)).mp z j hj
  rw [Nat.shiftRight_eq_div_pow]
  have t : (w / 2^(44*j) % 2^44).testBit 43 = false := by
    have b := congrArg (fun v => Nat.testBit v 43) a
    simp only [Nat.testBit_and,Nat.testBit_two_pow_self,Bool.and_true,Nat.zero_testBit] at b
    exact b
  rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_false_iff_not] at t
  have := small j hj
  omega

theorem flat0 : flat Tables.phiPart0 190650 = true := by decide +kernel
theorem flat1 : flat Tables.phiPart1 190650 = true := by decide +kernel
theorem flat2 : flat Tables.phiPart2 55396 = true := by decide +kernel
/-- The stored feature bank meets the inclusive bound required by the contour tests at every address. -/
theorem phi_small (j : ℕ) : Tables.phi.nat j ≤ 2^43 := by
  rw [TableCodec.Bank.nat]
  split
  · rename_i h
    change j < 436696 at h
    have lt : j % 190650 < 190650 := Nat.mod_lt _ (by decide)
    have c : j/190650 = 0 ∨ j/190650 = 1 ∨ j/190650 = 2 := by omega
    change (Tables.phi.parts.get 0 2 (j/190650) >>> (44*(j%190650))) % 2^44 ≤ 2^43
    rcases c with c | c | c <;> rw [c]
    · exact flat_read flat0 lt
    · exact flat_read flat1 lt
    · exact flat_read flat2 (by omega)
  · exact Nat.zero_le _

end RealWalk
