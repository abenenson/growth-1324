module

public import Growth1324.Lower.JoiningCell.EndpointScores

/-! # Placements by their smallest label

`place` counts placements in an interval of gaps. Here the smallest used
gap is fixed instead. The hits of a code are the case of gap zero, also
for the empty code, and every recursion below has only nonnegative terms.
The second reading, `meet`, follows the mirrored order.
-/
@[expose] public section
namespace Domino.Checker.Direct.Cuts.GapStep
open Forest Finset

/-- The first gap open to the children of a root placed at `j`. -/
def low (p : Code) (j : ℕ) := j - width p j

theorem low_le (p : Code) (j : ℕ) : low p j ≤ j := Nat.sub_le _ _

/-- Gaps in `[l,m]` whose children can reach `l`. -/
def span (p : Code) (l m : ℕ) := (Ico l (m+1)).filter fun k ↦ low p k ≤ l

theorem mem_span {p : Code} {l m k : ℕ} :
    k ∈ span p l m ↔ (l ≤ k ∧ k ≤ m) ∧ low p k ≤ l := by
  rw [span,mem_filter,mem_Ico,Nat.lt_succ_iff]

theorem span_self (p : Code) (j : ℕ) : span p j j = {j} := by
  ext k
  rw [mem_span,mem_singleton]
  constructor
  · rintro ⟨h,_⟩
    omega
  · intro h
    subst h
    exact ⟨⟨le_rfl,le_rfl⟩,low_le _ _⟩

/-- Placements in gaps up to `m` with smallest label exactly `l`. The empty
forest counts once, at `l = m`. -/
def touch (p : Code) : Forest → ℕ → ℕ → ℕ
  | .nil, l, m => if l = m then 1 else 0
  | .node c f, l, m => ∑ k ∈ span p l m, touch p c l k * ∑ v ∈ Ico k (m+1), touch p f v m

/-- The same count for the mirrored forest, split at its last root. -/
def meet (q : Code) : Forest → ℕ → ℕ → ℕ
  | .nil, a, b => if a = b then 1 else 0
  | .node c f, a, b => ∑ u ∈ Ico a (b+1), meet q f a u * ∑ j ∈ span q u b, meet q c u j

theorem place_touch (p : Code) (F : Forest) {l m : ℕ} (h : l ≤ m) :
    place p F l m = ∑ v ∈ Ico l (m+1), touch p F v m := by
  induction F generalizing l m with
  | nil => simp [place,touch,h]
  | node c f hc hf =>
    rw [place]
    simp_rw [touch]
    refine (sum_congr rfl fun k hk ↦ ?_).trans (sum_comm' (s := Ico l (m+1))
      (t := fun v ↦ span p v m) (t' := Ico l (m+1))
      (s' := fun k ↦ Ico (floorGap p l k) (k+1)) ?_).symm
    · have hk := mem_Ico.mp hk
      have b : floorGap p l k ≤ k := max_le hk.1 (Nat.sub_le _ _)
      rw [← sum_mul,hc b,hf (Nat.le_of_lt_succ hk.2)]
    · intro v k
      simp only [mem_span,mem_Ico,floorGap,low]
      omega

theorem place_meet (q : Code) (F : Forest) {a b : ℕ} (h : a ≤ b) :
    place q F.mirror a b = ∑ v ∈ Ico a (b+1), meet q F v b := by
  induction F generalizing a b with
  | nil => simp [mirror,place,meet,h]
  | node c f hc hf =>
    trans ∑ u ∈ Ico a (b+1), place q f.mirror a u * ∑ j ∈ span q u b, meet q c u j
    · have one (j : ℕ) (hj : j ∈ Ico a (b+1)) :
          stop q (f.mirror.join (.node c.mirror .nil)) a j =
            ∑ u ∈ Ico (max a (low q j)) (j+1), place q f.mirror a u * meet q c u j := by
        rw [stop_last _ _ _ (mem_Ico.mp hj).1]
        trans ∑ i ∈ Ico a (j+1), ∑ u ∈ Ico (floorGap q i j) (j+1),
            stop q f.mirror a i * meet q c u j
        · refine sum_congr rfl fun i hi ↦ ?_
          have t : floorGap q i j ≤ j :=
            max_le (Nat.le_of_lt_succ (mem_Ico.mp hi).2) (Nat.sub_le _ _)
          rw [hc t,mul_sum]
        refine (sum_comm' (t' := Ico (max a (low q j)) (j+1))
          (s' := fun u ↦ Ico a (u+1)) ?_).trans (sum_congr rfl fun u hu ↦ ?_)
        · intro i u
          simp only [mem_Ico,floorGap,low]
          omega
        · have t : a ≤ u := (le_max_left _ _).trans (mem_Ico.mp hu).1
          rw [← sum_mul,stop_sum _ _ t]
      rw [mirror,stop_sum _ _ h,sum_congr rfl one]
      simp_rw [mul_sum]
      refine sum_comm' ?_
      intro j u
      simp only [mem_Ico,mem_span]
      omega
    · simp_rw [meet]
      refine (sum_congr rfl fun u hu ↦ ?_).trans (sum_comm' (s := Ico a (b+1))
        (t := fun v ↦ Ico v (b+1)) (t' := Ico a (b+1)) (s' := fun u ↦ Ico a (u+1)) ?_).symm
      · rw [hf (mem_Ico.mp hu).1,sum_mul]
      · intro v u
        simp only [mem_Ico]
        omega

/-- Using gap zero is having smallest label zero. No case is excluded. -/
theorem hit_touch (p : Code) (F : Forest) : hit p F = touch p F 0 p.length := by
  have e : place p F 0 p.length =
      touch p F 0 p.length + ∑ v ∈ Ico 1 (p.length+1), touch p F v p.length := by
    rw [place_touch p F (Nat.zero_le _),sum_eq_sum_Ico_succ_bot (Nat.succ_pos _)]
  by_cases h : p = []
  · subst h
    simpa [hit,omitted,allAt] using e
  have hl := List.length_pos_iff.mpr h
  rw [hit,omitted,ite_eq_right (by simpa using h),tail,all_part _ _ hl le_rfl,allAt,e,
    ← place_touch p F hl,Nat.add_sub_cancel]

theorem hit_meet (q : Code) (F : Forest) : hit q F.mirror = meet q F 0 q.length := by
  have e : place q F.mirror 0 q.length =
      meet q F 0 q.length + ∑ v ∈ Ico 1 (q.length+1), meet q F v q.length := by
    rw [place_meet q F (Nat.zero_le _),sum_eq_sum_Ico_succ_bot (Nat.succ_pos _)]
  by_cases h : q = []
  · subst h
    simpa [hit,omitted,allAt] using e
  have hl := List.length_pos_iff.mpr h
  rw [hit,omitted,ite_eq_right (by simpa using h),tail,all_part _ _ hl le_rfl,allAt,e,
    ← place_meet q F hl,Nat.add_sub_cancel]

/-! ### Every count is bounded by the unrestricted one -/

theorem place_right (p : Code) (F : Forest) {l m n : ℕ} (h : m ≤ n) :
    place p F l m ≤ place p F l n := by
  induction F generalizing l with
  | nil => exact le_rfl
  | node c f _ hf =>
    rw [place,place]
    exact (sum_le_sum fun k _ ↦ Nat.mul_le_mul_left _ hf).trans
      (sum_le_sum_of_subset (Ico_subset_Ico le_rfl (Nat.succ_le_succ h)))

theorem touch_zero (p : Code) (F : Forest) {l m : ℕ} (h : m < l) : touch p F l m = 0 := by
  cases F with
  | nil => exact ite_eq_right h.ne'
  | node c f =>
    refine sum_eq_zero fun k hk ↦ ?_
    have := (mem_span.mp hk).1
    omega

theorem meet_zero (q : Code) (F : Forest) {a b : ℕ} (h : b < a) : meet q F a b = 0 := by
  cases F with
  | nil => exact ite_eq_right h.ne'
  | node c f =>
    refine sum_eq_zero fun k hk ↦ ?_
    have := mem_Ico.mp hk
    omega

theorem touch_le {p : Code} (F : Forest) {l m : ℕ} (hm : m ≤ p.length) :
    touch p F l m ≤ allAt p F := by
  rcases Nat.lt_or_ge m l with h|h
  · rw [touch_zero p F h]
    exact Nat.zero_le _
  refine le_trans ?_ ((restrict_left p F (Nat.zero_le l)).trans (place_right p F hm))
  rw [place_touch p F h]
  exact single_le_sum (f := fun v ↦ touch p F v m) (fun _ _ ↦ Nat.zero_le _)
    (mem_Ico.mpr ⟨le_rfl,Nat.lt_succ_of_le h⟩)

theorem meet_le {q : Code} (F : Forest) {a b : ℕ} (hb : b ≤ q.length) :
    meet q F a b ≤ allAt q F.mirror := by
  rcases Nat.lt_or_ge b a with h|h
  · rw [meet_zero q F h]
    exact Nat.zero_le _
  refine le_trans ?_ ((restrict_left q F.mirror (Nat.zero_le a)).trans (place_right q _ hb))
  rw [place_meet q F h]
  exact single_le_sum (f := fun v ↦ meet q F v b) (fun _ _ ↦ Nat.zero_le _)
    (mem_Ico.mpr ⟨le_rfl,Nat.lt_succ_of_le h⟩)

end Domino.Checker.Direct.Cuts.GapStep
