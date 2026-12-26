module

public import Growth1324.Lower.Finite.Jumps.MarkedWordSum

/-! # Exact reversed matching of complete words

A list on each side is read from the terminal end. Reverse the first,
pair it with the second and assign zero to unequal lengths. The result
solves the two positive recursions for the actual joint forest series.
-/
@[expose] public section
namespace Domino.Checker.Direct.Cuts.Jump
open Finset
noncomputable section

def along (J : Kernel) (B : ℝ) : List Code → Test
  | [], [] => B
  | a :: xs, b :: ys => J a b * along J B xs ys
  | _, _ => 0

def align (z d : ℝ) (xs : List Code) := along (interaction z d) (z⁻¹/d) xs.reverse

def matched (z d : ℝ) (p q : Code) :=
  read z d p (fun xs ↦ read z d q (align z d xs))

def need (z d : ℝ) (p : Code) (ys : List Code) :=
  align z d [] ys + ∑ t ∈ jumps p, read z d (rest p t)
    (fun xs ↦ align z d (xs ++ [label p t]) ys)

def waitFor (z d : ℝ) (p q : Code) := read z d q (need z d p)

variable (z d : ℝ) (p q : Code)

theorem matched_eq :
    matched z d p q = waitFor z d p q + left z d (matched z d) p q := by
  conv_lhs => rw [matched,depart]
  rw [add_right_comm]
  unfold waitFor need
  rw [read_add,read_sum]
  refine congrArg (· + _) (congrArg (_ + ·) ?_)
  exact sum_congr rfl fun _ _ ↦ read_swap z d _ q _

theorem need_nil : need z d p [] = z⁻¹/d := by
  simp [need,align,along,read_zero]

theorem need_cons (b : Code) (ys : List Code) :
    need z d p (b::ys) =
      ∑ t ∈ jumps p, interaction z d (label p t) b *
        read z d (rest p t) (fun xs ↦ align z d xs ys) := by
  simp [need,align,along,read_mul]

theorem wait_eq :
    waitFor z d p q =
      (z⁻¹/d + both (interaction z d) (matched z d) p q) +
      right z d (waitFor z d) p q := by
  conv_lhs => rw [waitFor,arrive,need_nil]
  rw [add_right_comm]
  refine congrArg (· + _) (congrArg (z⁻¹ / d + ·) ?_)
  simp only [need_cons,read_sum,read_mul,both,matched]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦
    congrArg (_ * ·) (read_swap z d _ _ (align z d)).symm

variable {p q : Code} {g : ℕ} {r : ℝ}
/-- At a small root, reversed matching gives `joint` for a whole left code and a normal right code. -/
theorem match_joint (hr : SmallRoot g r) (hp : Whole p) (hq : Normal q) :
    matched (rate g) (den g r) p q = joint (rate g) p q := by
  induction p using WellFounded.induction (measure (fun a : Code ↦ a.length)).wf generalizing q with
  | h p ih =>
    rw [matched_eq,first_eq hr hp hq]
    refine congrArg₂ (· + ·) ?_ ?_
    · induction q using WellFounded.induction (measure (fun a : Code ↦ a.length)).wf with
      | h q it =>
        rw [wait_eq,last_eq hr hp hq,seed]
        refine congrArg₂ (· + ·) (congrArg ((rate g)⁻¹ / den g r + ·) ?_) ?_
        · unfold both
          exact sum_congr rfl fun x hx ↦ sum_congr rfl fun y _ ↦
            congrArg (_ * ·) (ih _ (shorter hx).1 (rest_whole hp hx) (hq.take (fromGap y)))
        · unfold right
          exact sum_congr rfl fun y hy ↦
            congrArg (_ * ·) (it _ (shorter hy).2 (hq.take (fromGap y)))
    · unfold left
      exact sum_congr rfl fun x hx ↦
        congrArg (_ * ·) (ih _ (shorter hx).1 (rest_whole hp hx) hq)

theorem unmatched {J : Kernel} {B : ℝ} {xs ys : List Code} (h : xs.length ≠ ys.length) :
    along J B xs ys = 0 := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [along]
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      rw [along,ih (by simpa using h),mul_zero]

end
end Domino.Checker.Direct.Cuts.Jump
