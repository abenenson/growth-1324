module

public import Growth1324.Lower.JoiningCell.PromotionDifferences
public import Growth1324.Lower.Law.Context.DeletedProfiles

/-! # Single-root placements as positive increments

For the first root of a forest, sum the contributions of all starts
to a given destination. For the last root, each start multiplies the
cumulative weight of the earlier roots. A separate tied term survives
on either side. The empty increment occupies a step of length one.
-/
@[expose] public section
namespace Domino.Checker.Direct.Cuts.Jump
open Forest Finset

abbrev Index := Σ _ : ℕ, ℕ

def starts (p : Code) (j : ℕ) :=
  if j = 0 then (∅ : Finset ℕ) else Ico (j-width p j) (j+1)

def jumps (p : Code) := (range (p.length+1)).sigma (starts p)

def fromGap (t : Index) := min t.2 (t.1 - 1)
def label (p : Code) (t : Index) := part p t.2 t.1
def rest (p : Code) (t : Index) := part p t.1 p.length
def before (p : Code) (t : Index) := p.take (fromGap t)

variable {p : Code} {j i l : ℕ} {t : Index}

theorem bounds (h : t ∈ jumps p) :
    0 < t.1 ∧ t.1 ≤ p.length ∧ t.1 - width p t.1 ≤ t.2 ∧ t.2 ≤ t.1 := by
  obtain ⟨hj,hi⟩ := mem_sigma.mp h
  rw [mem_range] at hj
  unfold starts at hi
  split at hi
  · simp at hi
  rw [mem_Ico] at hi
  omega

theorem complete (h : t ∈ jumps p) : Whole (label p t) := by
  obtain ⟨_,le,lo,hi⟩ := bounds h
  exact whole_part p hi le (by omega)

theorem shorter (h : t ∈ jumps p) :
    (rest p t).length < p.length ∧ (before p t).length < p.length := by
  obtain ⟨a,b,_⟩ := bounds h
  rw [rest,before,fromGap,length_part,List.length_take]
  omega

theorem rest_whole (hp : Whole p) (h : t ∈ jumps p) : Whole (rest p t) :=
  whole_part p (bounds h).2.1 le_rfl (by rw [hp.2]; omega)

theorem empty (p : Code) (c : Forest) (j : ℕ) :
    hit (part p j j) c = 1 := by
  have e : part p j j = [] := List.length_eq_zero_iff.mp (by simp [length_part])
  rw [e,hit]
  simp only [omitted,List.isEmpty_nil,ite_true,Nat.sub_zero,allAt,List.length_nil]
  exact (end_zero _ _).2

theorem increments (c : Forest) (h : i ≤ j) (hj : j ≤ p.length) :
    ∑ k ∈ Ico i (j+1), hit (part p k j) c = place p c i j := by
  induction h using Nat.decreasingInduction with
  | self =>
    rw [← all_part _ _ le_rfl hj]
    have e : part p j j = [] := List.length_eq_zero_iff.mp (by simp [length_part])
    simp [e,hit,omitted]
  | of_succ i hi ih =>
    rw [sum_eq_sum_Ico_succ_bot (by omega),ih,← all_part _ _ hi hj,
      ← all_part _ _ (by omega : i ≤ j) hj,hit]
    have ne : part p i j ≠ [] := List.length_pos_iff.mp (by rw [length_part]; omega)
    have e : omitted (part p i j) c = allAt (part p (i+1) j) c := by
      simp only [omitted,List.isEmpty_iff,ite_eq_right ne]
      rw [tail,length_part,min_eq_left (by omega)]
      have he := Motif.Context.part_part (l := i) (Nat.le_succ i) hi hj
      rw [show i.succ - i = 1 by omega] at he
      rw [he]
    rw [← e,Nat.sub_add_cancel (omitted_le _ _)]

private theorem cumulative (u v : ℕ → ℕ) (j l : ℕ) :
    (∑ k ∈ range (j+1), u k * ∑ i ∈ Ico (max k l) (j+1), v i) =
    ∑ i ∈ Ico l (j+1), (∑ k ∈ range (i+1), u k) * v i := by
  have cols (k : ℕ) :
      Ico (max k l) (j+1) = (Ico l (j+1)).filter (k ≤ ·) := by
    ext i
    simp only [mem_Ico,mem_filter]
    omega
  simp only [cols,sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun i hi ↦ ?_
  have lt := (mem_Ico.mp hi).2
  have eq : range (i+1) = (range (j+1)).filter (· ≤ i) := by
    ext k
    simp only [mem_range,mem_filter]
    omega
  rw [eq,sum_mul,sum_filter]

theorem first (hp : Normal p) (c f : Forest) :
    allAt p (.node c f) = allAt p f +
      ∑ t ∈ jumps p, hit (label p t) c * allAt (rest p t) f := by
  rw [all_node,jumps,sum_sigma,sum_range_succ',sum_range_succ']
  simp only [rest,label,starts,ite_true,sum_empty,hp.full,add_zero,
    Nat.zero_sub,show part p 0 0 = [] from List.length_eq_zero_iff.mp (by simp [length_part]),
    show allAt [] c = 1 from (end_zero [] c).2,mul_one]
  rw [add_comm]
  congr 1
  refine sum_congr rfl fun j hj ↦ ?_
  have hj' : j+1 ≤ p.length := mem_range.mp hj
  rw [ite_eq_right (by omega),← sum_mul,increments c (Nat.sub_le ..) hj',
    all_part _ _ (Nat.sub_le ..) hj',mul_comm]

theorem last_gap (hp : Normal p) (c f : Forest) (hj : j ≤ p.length) :
    stop p (f.join (.node c .nil)) 0 j =
      stop p f 0 j + ∑ i ∈ starts p j,
        hit (part p i j) c * allAt (p.take (min i (j-1))) f := by
  rw [stop_last _ _ _ (Nat.zero_le _),Nat.Ico_zero_eq_range]
  have eq (k : ℕ) (hk : k ∈ range (j+1)) :
      place p c (floorGap p k j) j =
        ∑ i ∈ Ico (max k (j-width p j)) (j+1), hit (part p i j) c :=
    (increments c (max_le (Nat.le_of_lt_succ (mem_range.mp hk)) (Nat.sub_le ..)) hj).symm
  rw [sum_congr rfl (fun k hk ↦ congrArg (stop p f 0 k * ·) (eq k hk)),
    cumulative (stop p f 0) (fun i ↦ hit (part p i j) c)]
  cases j with
  | zero => simp [starts,empty]
  | succ j =>
    have prev (i : ℕ) (hi : i ≤ p.length) :
        (∑ k ∈ range (i+1), stop p f 0 k) = allAt (p.take i) f := by
      have t : part p 0 i = p.take i := by simpa [part,Normal] using hp.take i
      rw [← t,all_part _ _ (Nat.zero_le _) hi,stop_sum _ _ (Nat.zero_le _),Nat.Ico_zero_eq_range]
    rw [starts,ite_eq_right (by omega),sum_Ico_succ_top (Nat.sub_le ..),
      sum_Ico_succ_top (Nat.sub_le ..),empty,mul_one,one_mul,sum_range_succ,
      prev j (by omega)]
    simp only [Nat.succ_sub_one,min_eq_right (Nat.le_succ j)]
    have same := sum_congr (s₁ := Ico (j+1-width p (j+1)) (j+1)) rfl
      (fun i hi ↦ show (∑ k ∈ range (i+1), stop p f 0 k) * hit (part p i (j+1)) c =
          hit (part p i (j+1)) c * allAt (p.take (min i j)) f by
        have hi' : i ≤ j := Nat.le_of_lt_succ (mem_Ico.mp hi).2
        rw [min_eq_left hi',prev _ (by omega),mul_comm])
    rw [same]
    omega

theorem last (hp : Normal p) (c f : Forest) :
    allAt p (f.join (.node c .nil)) = allAt p f +
      ∑ t ∈ jumps p, hit (label p t) c * allAt (before p t) f := by
  simp only [allAt,stop_sum _ _ (Nat.zero_le _),Nat.Ico_zero_eq_range,jumps,sum_sigma]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j hj ↦ ?_
  simpa only [label,before,fromGap,allAt,stop_sum _ _ (Nat.zero_le _),Nat.Ico_zero_eq_range] using
    last_gap hp c f (Nat.le_of_lt_succ (mem_range.mp hj))

def casesAt (p : Code) := insert none ((jumps p).image some)

def head (p : Code) : Option Index → Code
  | none => []
  | some t => label p t

def next (op : Code → Index → Code) (p : Code) : Option Index → Code
  | none => p
  | some t => op p t

theorem cases_sum {R : Type} [AddCommMonoid R] (p : Code) (F : Option Index → R) :
    (∑ t ∈ casesAt p, F t) = F none + ∑ t ∈ jumps p, F (some t) := by
  rw [casesAt,sum_insert (by simp),sum_image (Function.Injective.injOn
    (fun _ _ ↦ Option.some.inj))]

theorem tie (c : Forest) : hit [] c = 1 := by
  simp only [hit,omitted,List.isEmpty_nil,ite_true,Nat.sub_zero,allAt,List.length_nil]
  exact (end_zero _ c).2

theorem front (hp : Normal p) (c f : Forest) :
    allAt p (.node c f) =
      ∑ t ∈ casesAt p, hit (head p t) c * allAt (next rest p t) f := by
  rw [first hp,cases_sum,head,tie,one_mul]
  rfl

theorem back (hp : Normal p) (c f : Forest) :
    allAt p (Forest.node c f).mirror =
      ∑ t ∈ casesAt p, hit (head p t) c.mirror * allAt (next before p t) f.mirror := by
  rw [Forest.mirror,last hp,cases_sum,head,tie,one_mul]
  rfl

theorem valid {x : Option Index} (h : x ∈ casesAt p) :
    Whole (head p x) ∧ (Whole p → Whole (next rest p x)) ∧
      (Normal p → Normal (next before p x)) := by
  cases x with
  | none => exact ⟨whole_nil,id,id⟩
  | some t =>
    have ht : t ∈ jumps p := by simpa [casesAt] using h
    exact ⟨complete ht,fun hp ↦ rest_whole hp ht,fun hp ↦ hp.take _⟩

end Domino.Checker.Direct.Cuts.Jump
