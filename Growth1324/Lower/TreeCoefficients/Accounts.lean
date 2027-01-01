module

public import Growth1324.Lower.TreeCoefficients.Labels

@[expose] public section

namespace Growth1324.Lower.TreeCoefficients
open BlockRenewal MaskedJoins MaskedJoins.ReadingMap TreeGaps
open scoped ENNReal Classical
noncomputable section
variable {B : Library}

def off (h : ℚ) (A : Forest) := if A = [] then (1 : ℚ) else h
def allow (A S : Forest) := if A = [] ∧ S = [] then (0 : ℚ) else 1
def back (h : ℚ) (A : Forest) : Forest → ℚ
  | [] => 1
  | a::S => if [] = MaskedJoins.children a then off h A * (allow A S * back h A S) else 0

theorem off_eq (h : ℚ) (A : Forest) : (off h A : ℝ) = offset h A := by
  unfold off offset
  split <;> simp

theorem allow_eq (A S : Forest) : (allow A S : ℝ) = permit A S := by
  unfold allow permit
  split <;> simp

theorem back_eq (h : ℚ) (A S : Forest) : (back h A S : ℝ) = loop h A S := by
  induction S with
  | nil => simp [back,loop]
  | cons a S ih =>
    rw [back,loop]
    split
    · simp [off_eq,allow_eq,ih]
    · simp

def Accounts (h : ℝ) (t : Table B) (v : Values B) (x : Label B) (s : Series B) :=
  Matches h t v x (total v s)

namespace Accounts
variable {h : ℝ} {t : Table B} {v : Values B} {x y : Label B} {s u : Series B}

theorem zero : Accounts h t v (.lit 0) 0 := by
  simpa [Accounts,total] using (Matches.zero (h := h) (t := t) (v := v))

theorem delta (H : Forest) :
    Accounts h t v (.lit (if H = [] then 1 else 0))
      (fun J => if H = [] ∧ J = [] then 1 else 0) := by
  by_cases e : H = [] <;> simp [Accounts,Matches,Label.eval_lit,total,e,mul_ite,pay]

theorem add (a : Accounts h t v x s) (b : Accounts h t v y u) :
    Accounts h t v (.add x y) (fun J => s J + u J) := by
  unfold Accounts at *
  simpa only [total,mul_add,tsum_add] using a.add b

theorem scale {q : ℚ} {z : ℝ} (a : Accounts h t v x s) (eq : (q : ℝ) = z) (nz : 0 ≤ z) :
    Accounts h t v (.scale q x) (fun J => ENNReal.ofReal z * s J) := by
  unfold Accounts at *
  have e : total v (fun J => ENNReal.ofReal z * s J) = ENNReal.ofReal z * total v s := by
    simp only [total,← ENNReal.tsum_mul_left]
    exact tsum_congr fun _ => mul_left_comm _ _ _
  rw [e]
  exact (Matches.lit eq nz).mul a

theorem guard (a : Accounts h t v x s) (P : Prop) :
    Accounts h t v (.guard P x) (fun J => if P then s J else 0) := by
  by_cases e : P
  · simpa only [Label.guard,ite_eq_left e] using a
  · simp only [Label.guard,ite_eq_right e]
    exact zero

theorem sum {α : Type} [Finite α] (l : Listing α) {f : α → Label B} {g : α → Series B}
    (u : ∀ i, Accounts h t v (f i) (g i)) :
    Accounts h t v (.sum l f) (fun J => ∑' i, g i J) := by
  unfold Accounts at *
  have e : total v (fun J => ∑' i, g i J) = ∑' i, total v (g i) := by
    simp only [total,← ENNReal.tsum_mul_left]
    exact tsum_comm
  rw [e]
  exact Matches.sum l u

end Accounts
end
end Growth1324.Lower.TreeCoefficients
