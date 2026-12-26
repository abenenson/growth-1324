module

public import Growth1324.Lower.JoiningCell.Expansion.ExpansionLimit
public import Growth1324.Shared.Forest
public import Mathlib.Algebra.BigOperators.Intervals

/-! # Forest placements in absolute gaps

Choose the gap of the first root. Its children may use gaps in the allowed
suffix ending at that gap, and its right siblings start at that gap
or later. In an empty list the last gap is the initial gap.
-/
@[expose] public section
namespace Domino.Checker.Direct
open Finset Forest

def floorGap (p : Code) (i j : ℕ) := max i (j-width p j)

def place (p : Code) : Forest → ℕ → ℕ → ℕ
  | .nil, _, _ => 1
  | .node c f, l, m => ∑ j ∈ Ico l (m+1),
      place p c (floorGap p l j) j * place p f j m

def stop (p : Code) : Forest → ℕ → ℕ → ℕ
  | .nil, l, m => if l = m then 1 else 0
  | .node c f, l, m => ∑ j ∈ Ico l (m+1),
      place p c (floorGap p l j) j * stop p f j m

variable {p : Code} {l m i j : ℕ}

theorem stop_sum (p : Code) (f : Forest) (h : l ≤ m) :
    place p f l m = ∑ i ∈ Ico l (m+1), stop p f l i := by
  induction f generalizing l with
  | nil => simp [place,stop,mem_Ico,h]
  | node c f _ ih =>
    rw [place]
    simp_rw [stop]
    rw [← sum_Ico_Ico_comm]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [← mul_sum,← ih (Nat.le_of_lt_succ (mem_Ico.mp hi).2)]

theorem stop_last (p : Code) (f c : Forest) (h : l ≤ m) :
    stop p (f.join (.node c .nil)) l m =
      ∑ i ∈ Ico l (m+1), stop p f l i * place p c (floorGap p i m) m := by
  induction f generalizing l with
  | nil => simp [join,stop,mem_Ico,h]
  | node d f _ ih =>
    rw [join,stop]
    simp_rw [stop,sum_mul]
    rw [← sum_Ico_Ico_comm]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [ih (Nat.le_of_lt_succ (mem_Ico.mp hi).2),mul_sum]
    simp only [mul_assoc]

theorem floor_shift (p : Code) (hk : j ≤ m-l) :
    floorGap (part p l m) i j + l = floorGap p (i+l) (j+l) := by
  unfold floorGap
  rw [width_part _ _ _ _ hk,Nat.add_comm l j]
  omega

theorem place_shift (p : Code) (f : Forest) (hj : j ≤ m-l) :
    place (part p l m) f i j = place p f (i+l) (j+l) := by
  induction f generalizing i j with
  | nil => rfl
  | node c f hc hf =>
    rw [place,place,show j+l+1 = j+1+l by omega,← sum_Ico_add']
    refine sum_congr rfl fun k hk ↦ ?_
    have h := Nat.le_of_lt_succ (mem_Ico.mp hk).2
    rw [hc (h.trans hj),floor_shift _ (h.trans hj),hf hj]

theorem stop_shift (p : Code) (f : Forest) (hj : j ≤ m-l) :
    stop (part p l m) f i j = stop p f (i+l) (j+l) := by
  induction f generalizing i with
  | nil => simp [stop]
  | node c f _ hf =>
    rw [stop,stop,show j+l+1 = j+1+l by omega,← sum_Ico_add']
    refine sum_congr rfl fun k hk ↦ ?_
    have h := Nat.le_of_lt_succ (mem_Ico.mp hk).2
    rw [place_shift _ _ (h.trans hj),floor_shift _ (h.trans hj),hf]

def allAt (p : Code) (f : Forest) := place p f 0 p.length
def endAt (p : Code) (f : Forest) := stop p f 0 p.length

theorem all_part (p : Code) (f : Forest) (hl : l ≤ m) (hm : m ≤ p.length) :
    allAt (part p l m) f = place p f l m := by
  rw [allAt,length_part,min_eq_left (by omega),place_shift _ _ le_rfl,Nat.zero_add,
    Nat.sub_add_cancel hl]

theorem end_prefix (hp : Normal p) (f : Forest) (hm : m ≤ p.length) :
    endAt (p.take m) f = stop p f 0 m := by
  have h : part p 0 m = p.take m := by simpa [part,Normal] using hp.take m
  rw [← h,endAt,length_part,min_eq_left (by omega),stop_shift _ _ le_rfl]
  simp

theorem end_zero (p : Code) (f : Forest) : stop p f 0 0 = 1 ∧ place p f 0 0 = 1 := by
  induction f with
  | nil => simp [stop,place]
  | node c f hc hf => simp [stop,place,floorGap,hc,hf]

theorem all_prev (hp : Normal p) (ne : p ≠ []) (f : Forest) :
    allAt p f = allAt (prev p) f + endAt p f := by
  have hl := List.length_pos_iff.mpr ne
  rw [allAt,stop_sum _ _ (Nat.zero_le _),sum_Ico_succ_top (Nat.zero_le _)]
  congr 1
  rw [allAt,stop_sum _ _ (Nat.zero_le _),prev,List.length_take,min_eq_left (by omega),
    Nat.sub_add_cancel hl]
  refine sum_congr rfl fun i hi ↦ ?_
  have h := (mem_Ico.mp hi).2
  have hi' : i ≤ (p.take (p.length-1)).length := by rw [List.length_take]; omega
  rw [← end_prefix hp _ h.le,← end_prefix (hp.take _) _ hi',List.take_take,min_eq_left (by omega)]

theorem end_node (hp : Normal p) (c f : Forest) :
    endAt p (Forest.node c f).mirror =
      ∑ i ∈ range (p.length+1), endAt (p.take i) f.mirror *
        allAt (part p (floorGap p i p.length) p.length) c.mirror := by
  rw [endAt,mirror,stop_last _ _ _ (Nat.zero_le _),Nat.Ico_zero_eq_range]
  refine sum_congr rfl fun i hi ↦ ?_
  have h := mem_range.mp hi
  rw [end_prefix hp _ (by omega),all_part _ _ (by unfold floorGap; omega) le_rfl]

theorem all_node (p : Code) (c f : Forest) :
    allAt p (Forest.node c f) =
      ∑ j ∈ range (p.length+1), allAt (part p j p.length) f *
        allAt (part p (j-width p j) j) c := by
  rw [allAt,place,Nat.Ico_zero_eq_range]
  refine sum_congr rfl fun j hj ↦ ?_
  have h := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [all_part _ _ h le_rfl,all_part _ _ (Nat.sub_le ..) h,mul_comm]
  simp [floorGap]

end Domino.Checker.Direct
