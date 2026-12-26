import Growth1324.Upper.Check.Contours.Close.RoundedProducts

/-! The sign guard and the carry guard cannot be dropped. Every other premise holds for these
small kits, and the word is wrong.

Two lanes of 8 bits, one feature, a shift by 1 and the bias 8. Coefficients are biased by 4. -/
namespace CloseRule.Guards
open Packed

def modes : ℕ → Mode := fun _ => .nearest

/-- Coefficients `-3` and `1`. -/
def borrow : Kit := ⟨[1281],4369,1028,257,0⟩
def borrowC (_ l : ℕ) : ℤ := if l = 0 then -3 else 1

theorem borrow_is : borrow.Is 1 1 8 2 0 4 8 8 modes borrowC :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem borrow_good : (word borrow 1 1 (fun _ => 1) : ℤ) =
    pack 8 2 (fun l => rd 1 .nearest (exact 1 (fun _ => 1) 0 borrowC l) + 8) := by
  decide +kernel

/-- Lane 0 falls below zero and takes one from lane 1, whose own value is in range. -/
theorem borrow_bad : ¬ valueAt 8 1 8 (word borrow 1 1 (fun _ => 19)) =
    rd 1 .nearest (exact 1 (fun _ => 19) 0 borrowC 1) := by
  decide +kernel

/-- Coefficients `3` and `1`. -/
def carry : Kit := ⟨[1287],4369,1028,257,0⟩
def carryC (_ l : ℕ) : ℤ := if l = 0 then 3 else 1

theorem carry_is : carry.Is 1 1 8 2 0 4 8 8 modes carryC :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem carry_good : (word carry 1 1 (fun _ => 1) : ℤ) =
    pack 8 2 (fun l => rd 1 .nearest (exact 1 (fun _ => 1) 0 carryC l) + 8) := by
  decide +kernel

/-- Lane 0 exceeds its field and adds one to lane 1, whose own value is in range. -/
theorem carry_bad : ¬ valueAt 8 1 8 (word carry 1 1 (fun _ => 100)) =
    rd 1 .nearest (exact 1 (fun _ => 100) 0 carryC 1) := by
  decide +kernel

/-- Coefficients `0` and `-3`. The top lane falls below zero and the subtraction truncates. -/
def trunc : Kit := ⟨[260],4369,1028,257,0⟩
def truncC (_ l : ℕ) : ℤ := if l = 0 then 0 else -3

theorem trunc_is : trunc.Is 1 1 8 2 0 4 8 8 modes truncC :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem trunc_zero : raw trunc 1 (fun _ => 20) = 0 := by decide +kernel

theorem trunc_bad : ¬ valueAt 8 0 8 (word trunc 1 1 (fun _ => 20)) =
    rd 1 .nearest (exact 1 (fun _ => 20) 0 truncC 0) := by
  decide +kernel

end CloseRule.Guards
