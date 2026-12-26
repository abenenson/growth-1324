module

public import Growth1324.Lower.Finite.Jumps.ConsecutiveBlocks
public import Growth1324.Lower.Finite.Jumps.WordMatching

/-! # Block partitions with a weighted choice of mark at each block

The terminal end of the interval is processed first. An earlier gap
strictly decreases the length. A stop leaves exactly one initial run.
-/
@[expose] public section
namespace Domino.Checker.Direct.Cuts.Jump
open Finset
noncomputable section

def partition (z d : ℝ) : ℕ → Code → Test → ℝ
  | 0, p, F => run z d p * F []
  | n+1, p, F => run z d p * F [] + ∑ i ∈ range p.length,
      partition z d n (p.take i) (fun w ↦ F (suffix p i :: w))

def decorate (z d : ℝ) : List Code → Test → ℝ
  | [], F => F []
  | a::xs, F => decorate z d xs (fun w ↦ act z d a (fun c ↦ F (c :: w)))

variable {p q : Code} {g n : ℕ} {r : ℝ} {z d : ℝ}
/-- At a small root, partitioning a normal code with at least its length in steps and decorating gives `read`. -/
theorem partition_eq (hr : SmallRoot g r) (hp : Normal p) (h : p.length ≤ n) (F : Test) :
    read (rate g) (den g r) p F =
      partition (rate g) (den g r) n p (fun xs ↦ decorate (rate g) (den g r) xs F) := by
  induction n generalizing p F with
  | zero =>
    rw [blocks p hr hp,blockSum,show p.length = 0 by omega,sum_range_zero,add_zero]
    rfl
  | succ n ih =>
    rw [blocks p hr hp,blockSum,partition]
    refine congrArg (_ + ·) (sum_congr rfl fun i hi ↦ ?_)
    have e := mem_range.mp hi
    rw [atStart,ih (hp.take i) (by rw [List.length_take]; omega)]
    rfl

theorem partition_mono (hr : SmallRoot g r) (n : ℕ) (p : Code) {F G : Test}
    (h : ∀ w, F w ≤ G w) :
    partition (rate g) (den g r) n p F ≤ partition (rate g) (den g r) n p G := by
  induction n generalizing p F G with
  | zero => exact mul_le_mul_of_nonneg_left (h _) (Wider.paths_nn hr _ _)
  | succ n ih =>
    rw [partition,partition]
    exact add_le_add (mul_le_mul_of_nonneg_left (h _) (Wider.paths_nn hr _ _))
      (sum_le_sum fun i _ ↦ ih _ (fun _ ↦ h _))

theorem act_mul (hr : SmallRoot g r) (p : Code) (a : ℝ) (F : Code → ℝ) :
    act (rate g) (den g r) p (fun c ↦ a * F c) =
      a * act (rate g) (den g r) p F := by
  rw [action_eq hr,action_eq hr,mul_sum]
  exact sum_congr rfl fun _ _ ↦ mul_left_comm ..

theorem dec_mul (hr : SmallRoot g r) (xs : List Code) (a : ℝ) (F : Test) :
    decorate (rate g) (den g r) xs (fun w ↦ a * F w) =
      a * decorate (rate g) (den g r) xs F := by
  induction xs generalizing F with
  | nil => rfl
  | cons x xs ih => simp only [decorate,act_mul hr,ih]

theorem dec_add (hr : SmallRoot g r) (xs : List Code) (F G : Test) :
    decorate (rate g) (den g r) xs (fun w ↦ F w + G w) =
      decorate (rate g) (den g r) xs F + decorate (rate g) (den g r) xs G := by
  induction xs generalizing F G with
  | nil => rfl
  | cons x xs ih =>
    simp only [decorate,action_eq hr,mul_add,sum_add_distrib,ih]

theorem dec_zero (hr : SmallRoot g r) (xs : List Code) :
    decorate (rate g) (den g r) xs (fun _ ↦ 0) = 0 := by
  simpa using dec_mul hr xs 0 (fun _ ↦ 1)

theorem dec_sum {ι : Type} (hr : SmallRoot g r) (xs : List Code) (s : Finset ι)
    (F : ι → Test) :
    decorate (rate g) (den g r) xs (fun w ↦ ∑ i ∈ s, F i w) =
      ∑ i ∈ s, decorate (rate g) (den g r) xs (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dec_zero hr]
  | @insert x s hx ih => simp only [sum_insert hx,dec_add hr,ih]

theorem dec_act (hr : SmallRoot g r) (xs : List Code) (a : Code)
    (F : List Code → Code → ℝ) :
    decorate (rate g) (den g r) xs (fun w ↦ act (rate g) (den g r) a (F w)) =
      act (rate g) (den g r) a (fun c ↦ decorate (rate g) (den g r) xs (fun w ↦ F w c)) := by
  simp only [action_eq hr,dec_sum hr,dec_mul hr]

theorem dec_partition (hr : SmallRoot g r) (n : ℕ) (p : Code) (xs : List Code)
    (F : List Code → Test) :
    decorate (rate g) (den g r) xs (fun w ↦ partition (rate g) (den g r) n p (F w)) =
      partition (rate g) (den g r) n p
        (fun y ↦ decorate (rate g) (den g r) xs (fun w ↦ F w y)) := by
  induction n generalizing p F with
  | zero => simp only [partition,dec_mul hr]
  | succ n ih =>
    simp only [partition,dec_mul hr,dec_add hr,dec_sum hr]
    congr 1
    exact sum_congr rfl fun i _ ↦ ih _ (fun w y ↦ F w (suffix p i :: y))

theorem dec_snoc (z d : ℝ) (xs : List Code) (a : Code) (F : Test) :
    decorate z d (xs ++ [a]) F =
      act z d a (fun c ↦ decorate z d xs (fun w ↦ F (w ++ [c]))) := by
  induction xs generalizing F with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,decorate,ih]
    rfl

end
end Domino.Checker.Direct.Cuts.Jump
