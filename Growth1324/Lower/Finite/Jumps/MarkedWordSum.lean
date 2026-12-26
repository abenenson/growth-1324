module

public import Growth1324.Lower.Finite.Jumps.ConsecutiveJumps

/-! # A finite functional on words of marked increments

At each jump either pay the single coefficient or record the label.
Lists are in backwards order. Reading from the opposite end appends
the next mark on the right and gives exactly the same functional.
-/
@[expose] public section
namespace Domino.Checker.Direct.Cuts.Jump
open Finset
noncomputable section

abbrev Test := List Code → ℝ

def push (z d : ℝ) (a : Code) (F : Test) : Test :=
  fun w ↦ direct z d a [] * F w + F (a :: w)

def snoc (z d : ℝ) (a : Code) (F : Test) : Test :=
  fun w ↦ direct z d a [] * F w + F (w ++ [a])

def readAux (z d : ℝ) : ℕ → Code → Test → ℝ
  | 0, _, F => F []
  | n+1, p, F => F [] + ∑ x ∈ jumps p,
    readAux z d n (before p x) (push z d (label p x) F)

def read (z d : ℝ) (p : Code) := readAux z d p.length p

variable {p : Code} (z d : ℝ)

private theorem enough {n : ℕ} (hn : p.length ≤ n) (F : Test) :
    readAux z d (n+1) p F = readAux z d n p F := by
  induction n generalizing p F with
  | zero =>
    rw [readAux,readAux,sum_eq_zero (fun t ht ↦ by have := (shorter ht).2; omega),add_zero]
  | succ n ih =>
    conv_lhs => rw [readAux]
    conv_rhs => rw [readAux]
    congr 1
    exact sum_congr rfl fun t ht ↦ ih (by have := (shorter ht).2; omega) _

theorem read_eq {n : ℕ} (hn : p.length ≤ n) (F : Test) :
    readAux z d n p F = read z d p F := by
  induction n,hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => exact (enough z d hn F).trans ih

theorem read_last (p : Code) (F : Test) :
    read z d p F = F [] + ∑ t ∈ jumps p,
      read z d (before p t) (push z d (label p t) F) := by
  rw [← read_eq z d (Nat.le_succ p.length) F,readAux]
  congr 1
  exact sum_congr rfl fun t ht ↦ read_eq z d (shorter ht).2.le _

theorem commute (x y : Code) (F : Test) :
    snoc z d x (push z d y F) = push z d y (snoc z d x F) := by
  funext w
  simp only [snoc,push,List.cons_append]
  ring

theorem read_first (p : Code) (F : Test) :
    read z d p F = F [] + ∑ t ∈ jumps p,
      read z d (rest p t) (snoc z d (label p t) F) := by
  induction p using WellFounded.induction (measure (fun a : Code ↦ a.length)).wf generalizing F with
  | h p ih =>
    rw [read_last]
    congr 1
    have e (t : Index) (ht : t ∈ jumps p) :
        read z d (before p t) (push z d (label p t) F) =
        push z d (label p t) F [] +
        ∑ x ∈ through p (fromGap t), read z d (suffix (before p t) x.1)
          (push z d (label p t) (snoc z d (label p x) F)) := by
      rw [ih _ (shorter ht).2]
      simp_rw [commute]
      exact congrArg (_ + ·) (shift_front p (fromGap t) (fun a b ↦ read z d b
        (push z d (label p t) (snoc z d a F))))
    have u (t : Index) :
        read z d (rest p t) (snoc z d (label p t) F) =
        push z d (label p t) F [] +
        ∑ y ∈ behind p t.1, read z d (suffix (before p y) t.1)
          (push z d (label p y) (snoc z d (label p t) F)) := by
      rw [read_last]
      exact congrArg (_ + ·) (shift_back p t.1 (fun a b ↦ read z d b
        (push z d a (snoc z d (label p t) F))))
    rw [sum_congr rfl e]
    simp_rw [u,sum_add_distrib]
    exact congrArg (_ + ·) (pairs p (fun x y ↦ read z d (suffix (before p y) x.1)
      (push z d (label p y) (snoc z d (label p x) F)))).symm

theorem read_add (p : Code) (F G : Test) :
    read z d p (fun w ↦ F w + G w) = read z d p F + read z d p G := by
  unfold read
  generalize p.length = n
  induction n generalizing p F G with
  | zero => rfl
  | succ n ih =>
    rw [readAux,readAux,readAux,add_add_add_comm (F []),← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun t _ ↦ ?_
    rw [← ih]
    congr 1
    funext w
    simp only [push,mul_add]
    ring

theorem read_mul (p : Code) (a : ℝ) (F : Test) :
    read z d p (fun w ↦ a * F w) = a * read z d p F := by
  unfold read
  generalize p.length = n
  induction n generalizing p F with
  | zero => rfl
  | succ n ih =>
    rw [readAux,readAux,mul_add a,mul_sum]
    congr 1
    refine sum_congr rfl fun t _ ↦ ?_
    rw [← ih]
    congr 1
    funext w
    simp only [push]
    ring

theorem read_zero (p : Code) : read z d p (fun _ ↦ 0) = 0 := by
  simpa using read_mul z d p 0 (fun _ ↦ 1)

theorem read_sum {ι : Type} (p : Code) (s : Finset ι) (F : ι → Test) :
    read z d p (fun w ↦ ∑ i ∈ s, F i w) = ∑ i ∈ s, read z d p (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [read_zero]
  | @insert x s hx ih => simp only [sum_insert hx,read_add,ih]

theorem arrive (p : Code) (F : Test) :
    read z d p F = F [] +
      (∑ t ∈ jumps p, single z d p t * read z d (before p t) F) +
      ∑ t ∈ jumps p, read z d (before p t) (fun w ↦ F (label p t :: w)) := by
  conv_lhs => rw [read_last]
  unfold push
  simp only [read_add,read_mul,sum_add_distrib,add_assoc]
  rfl

theorem depart (p : Code) (F : Test) :
    read z d p F = F [] +
      (∑ t ∈ jumps p, single z d p t * read z d (rest p t) F) +
      ∑ t ∈ jumps p, read z d (rest p t) (fun w ↦ F (w ++ [label p t])) := by
  conv_lhs => rw [read_first]
  unfold snoc
  simp only [read_add,read_mul,sum_add_distrib,add_assoc]
  rfl

theorem read_swap (p q : Code) (F : List Code → Test) :
    read z d p (fun x ↦ read z d q (F x)) =
    read z d q (fun y ↦ read z d p (fun x ↦ F x y)) := by
  induction p using WellFounded.induction (measure (fun a : Code ↦ a.length)).wf generalizing F with
  | h p ih =>
    conv_lhs => rw [arrive]
    conv_rhs =>
      arg 4
      ext y
      rw [arrive]
    simp only [read_add,read_sum,read_mul]
    refine congrArg₂ (· + ·) (congrArg (_ + ·) ?_) ?_
    · refine sum_congr rfl fun t ht ↦ ?_
      rw [ih _ (shorter ht).2]
    · exact sum_congr rfl fun t ht ↦ ih _ (shorter ht).2 (fun x ↦ F (label p t :: x))

theorem read_mono {g : ℕ} {r : ℝ} (hr : SmallRoot g r) (p : Code)
    {F G : Test} (h : ∀ w, F w ≤ G w) :
    read (rate g) (den g r) p F ≤ read (rate g) (den g r) p G := by
  induction p using WellFounded.induction (measure (fun a : Code ↦ a.length)).wf generalizing F G with
  | h p ih =>
    rw [read_last,read_last _ _ _ G]
    refine add_le_add (h _) (sum_le_sum fun t ht ↦ ih _ (shorter ht).2 fun w ↦ ?_)
    exact add_le_add (mul_le_mul_of_nonneg_left (h w) (single_nn hr p t)) (h _)

end
end Domino.Checker.Direct.Cuts.Jump
