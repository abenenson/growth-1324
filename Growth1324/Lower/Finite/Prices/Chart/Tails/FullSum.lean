module

public import Growth1324.Lower.Finite.Prices.Chart.Tails.Statements
public import Growth1324.Lower.Finite.Prices.Chart.Tails.TailWalk

/-! # The coefficient of the ordinary checker is the full sum without its masked products

`Grid.extracted` leaves out the last prefix at the first cut and, in a full row, the whole tail at the
last cut. The two masks never meet, because a row that is not empty has different ends. So the
extracted coefficient and one or two named products give the sum over all cuts and all prefixes.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Checker.Direct.Chart.Whole
open Finset

/-! ## Double sums with two masks -/

/-- A double sum supported at a single place, with value `c` there. -/
theorem sum_spot {m n a b : ℕ} (c : ℕ) (ha : a ≤ n) (hb : b ≤ m) :
    ∑ v ∈ range (n+1), ∑ k ∈ range (m+1), (if v = a ∧ k = b then c else 0) = c := by
  have row : ∑ k ∈ range (m+1), (if a = a ∧ k = b then c else 0) = c := by
    refine Eq.trans (sum_eq_single_of_mem b (mem_range.mpr (Nat.lt_succ_of_le hb)) ?_) ?_
    · intro k _ ne
      exact ite_eq_right fun h ↦ ne h.2
    · exact ite_eq_left ⟨rfl,rfl⟩
  refine Eq.trans (sum_eq_single_of_mem a (mem_range.mpr (Nat.lt_succ_of_le ha)) ?_) row
  intro v _ ne
  exact sum_eq_zero fun k _ ↦ ite_eq_right fun h ↦ ne h.1

/-- The first mask acts at `v = 0`, `k = m`. When `f` is true, the second acts at `v = n`, `k = 0`. -/
theorem masked_term {m n v k : ℕ} (hm : 0 < m) (hk : k ≤ m) (f : Bool) (A B : ℕ → ℕ → ℕ) :
    (if v = 0 ∧ k = m then 0 else A v k) *
        (if f = true ∧ v = n ∧ m-k = m then 0 else B v (m-k)) +
      (if v = 0 ∧ k = m then A 0 m * B 0 0 else 0) +
      (if v = n ∧ k = 0 then (if f then A n 0 * B n m else 0) else 0) = A v k * B v (m-k) := by
  by_cases one : v = 0 ∧ k = m
  · have two : ¬ (v = n ∧ k = 0) := by omega
    rw [ite_eq_left one,ite_eq_left one,ite_eq_right two,Nat.zero_mul,Nat.zero_add,Nat.add_zero,
      one.1,one.2,Nat.sub_self]
  rw [ite_eq_right one,ite_eq_right one,Nat.add_zero]
  by_cases two : v = n ∧ k = 0
  · by_cases t : f = true
    · have mask : f = true ∧ v = n ∧ m-k = m := ⟨t,two.1,by omega⟩
      rw [ite_eq_left mask,ite_eq_left two,ite_eq_left t,Nat.mul_zero,Nat.zero_add,two.1,two.2,
        Nat.sub_zero]
    · have mask : ¬ (f = true ∧ v = n ∧ m-k = m) := fun h ↦ t h.1
      rw [ite_eq_right mask,ite_eq_left two,ite_eq_right t,Nat.add_zero]
  · have mask : ¬ (f = true ∧ v = n ∧ m-k = m) := fun h ↦ two ⟨h.2.1,by omega⟩
    rw [ite_eq_right mask,ite_eq_right two,Nat.add_zero]

/-- The masked double sum and the products that the masks remove. -/
theorem sum_masked {m n : ℕ} (hm : 0 < m) (f : Bool) (A B X Y : ℕ → ℕ → ℕ)
    (hX : ∀ v, ∀ k ≤ m, X v k = if v = 0 ∧ k = m then 0 else A v k)
    (hY : ∀ v, ∀ k ≤ m, Y v k = if f = true ∧ v = n ∧ k = m then 0 else B v k) :
    (∑ v ∈ range (n+1), ∑ k ∈ range (m+1), X v k * Y v (m-k)) + A 0 m * B 0 0 +
        (if f then A n 0 * B n m else 0) =
      ∑ v ∈ range (n+1), ∑ k ∈ range (m+1), A v k * B v (m-k) := by
  have one := sum_spot (m := m) (n := n) (A 0 m * B 0 0) (Nat.zero_le n) (le_refl m)
  have two := sum_spot (m := m) (n := n) (if f then A n 0 * B n m else 0) (le_refl n)
    (Nat.zero_le m)
  have all : ∑ v ∈ range (n+1), ∑ k ∈ range (m+1), A v k * B v (m-k) =
      ∑ v ∈ range (n+1), ∑ k ∈ range (m+1), (X v k * Y v (m-k) +
        (if v = 0 ∧ k = m then A 0 m * B 0 0 else 0) +
        (if v = n ∧ k = 0 then (if f then A n 0 * B n m else 0) else 0)) := by
    refine sum_congr rfl fun v _ ↦ sum_congr rfl fun k hk ↦ ?_
    have le := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [hX v k le,hY v (m-k) (Nat.sub_le _ _)]
    exact (masked_term hm le f A B).symm
  simp only [sum_add_distrib] at all
  rw [all,one,two]

/-! ## The coefficient of the ordinary checker -/

section
variable {g : Grid} {q : Plan} {p : Box → ℕ} {i j v k : ℕ}

theorem trim_bound {f : ℕ → Box} {n k : ℕ} (b : Bound (f k)) : Bound (trim f n k) := by
  unfold trim
  split
  · exact b
  exact ⟨by decide,by decide⟩

theorem empty_box (hp : p = Box.lo ∨ p = Box.hi) : p ⟨0,0⟩ = 0 := by
  rcases hp with rfl|rfl <;> rfl

/-- The first factor of the checker: the increment, without the last prefix at the first cut. -/
theorem first_factor (hp : p = Box.lo ∨ p = Box.hi) (hk : k ≤ (g.row i).key.length) :
    p (g.X i j v k) = if v = 0 ∧ k = (g.row i).key.length then 0
      else inc g p i k ((g.col j).x v) := by
  by_cases mask : v = 0 ∧ k = (g.row i).key.length
  · have out : ¬ k < (if v == 0 then (g.row i).key.length else (g.row i).key.length+1) := by
      rw [ite_eq_left (beq_iff_eq.mpr mask.1),mask.2]
      exact Nat.lt_irrefl _
    have x : g.X i j v k = ⟨0,0⟩ := ite_eq_right out
    rw [ite_eq_left mask,x,empty_box hp]
  · have x : g.X i j v k = (g.get ((g.row i).x k) ((g.col j).x v)).last := Grid.X_at (by omega)
    rw [ite_eq_right mask,inc,x]

/-- The second factor: the total, without the whole tail at the last cut of a full row. -/
theorem second_factor (hp : p = Box.lo ∨ p = Box.hi) (hk : k ≤ (g.row i).key.length) :
    p (g.Y i j v k) =
      if full g i = true ∧ v = (g.col j).key.length ∧ k = (g.row i).key.length then 0
      else suf g p i k ((g.col j).y v) := by
  by_cases mask : full g i = true ∧ v = (g.col j).key.length ∧ k = (g.row i).key.length
  · have both : (width (g.row i).key (g.row i).key.length == (g.row i).key.length &&
        v == (g.col j).key.length) = true :=
      (Bool.and_eq_true _ _).mpr ⟨mask.1,beq_iff_eq.mpr mask.2.1⟩
    have out : ¬ k < (if width (g.row i).key (g.row i).key.length == (g.row i).key.length &&
        v == (g.col j).key.length then (g.row i).key.length else (g.row i).key.length+1) := by
      rw [ite_eq_left both,mask.2.2]
      exact Nat.lt_irrefl _
    have y : g.Y i j v k = ⟨0,0⟩ := ite_eq_right out
    rw [ite_eq_left mask,y,empty_box hp]
  · have inside : k < (if width (g.row i).key (g.row i).key.length == (g.row i).key.length &&
        v == (g.col j).key.length then (g.row i).key.length else (g.row i).key.length+1) := by
      split
      · rename_i both
        have parts := (Bool.and_eq_true _ _).mp both
        exact lt_of_le_of_ne hk fun e ↦ mask ⟨parts.1,beq_iff_eq.mp parts.2,e⟩
      · exact Nat.lt_succ_of_le hk
    have y : g.Y i j v k = (g.get ((g.row i).y k) ((g.col j).y v)).total := ite_eq_left inside
    rw [ite_eq_right mask,suf,y]

/-- The cut at the end of a column reads column zero on the right and the column itself on the left. -/
theorem numer_eq (plan : q.Fits g) (hj : j < g.breadth) :
    numer g p i j = ∑ v ∈ range ((g.col j).key.length+1),
      pair g p i ((g.col j).x v) ((g.col j).y v) := by
  rw [sum_range_succ,(plan.stop j hj).1,(plan.stop j hj).2,numer,early]

theorem coefficient : Coefficient := by
  intro g q p i j hp plan fits loaded hj
  have masked := g.extracted_ok i j fits.size (plan.size j hj)
    (fun v hv k hk ↦ by
      rw [Grid.X]
      apply trim_bound
      exact (loaded.small k hk _ (plan.reads j hj v hv).1).2.1)
    (fun v hv k hk ↦ by
      rw [Grid.Y]
      apply trim_bound
      exact (loaded.small k hk _ (plan.reads j hj v hv).2).2.2) p hp
  have whole := sum_masked (n := (g.col j).key.length) fits.pos (full g i)
    (fun v k ↦ inc g p i k ((g.col j).x v)) (fun v k ↦ suf g p i k ((g.col j).y v))
    (fun v k ↦ p (g.X i j v k)) (fun v k ↦ p (g.Y i j v k))
    (fun _ _ hk ↦ first_factor hp hk) (fun _ _ hk ↦ second_factor hp hk)
  have start : inc g p i (g.row i).key.length ((g.col j).x 0) * suf g p i 0 ((g.col j).y 0) =
      p (g.get i j).last * p (g.get 0 0).total := by
    rw [inc,suf,fits.stop,fits.start.2,(plan.start j hj).1,(plan.start j hj).2]
  have stop : (if full g i then inc g p i 0 ((g.col j).x (g.col j).key.length) *
        suf g p i (g.row i).key.length ((g.col j).y (g.col j).key.length) else 0) =
      if full g i then p (g.get 0 0).total * p (g.get i j).total else 0 := by
    by_cases t : full g i = true
    · have same : (g.get 0 0).last = (g.get 0 0).total := rfl
      rw [ite_eq_left t,ite_eq_left t,inc,suf,fits.start.1,fits.whole t,(plan.stop j hj).1,
        (plan.stop j hj).2,same]
    · rw [ite_eq_right t,ite_eq_right t]
  rw [masked,← start,← stop,numer_eq plan hj]
  exact whole

/-! ## The size of the full sum -/

theorem end_le (hp : p = Box.lo ∨ p = Box.hi) {b : Box} (ok : Bound b) : p b ≤ cap := by
  rcases hp with rfl|rfl
  · exact ok.1.le
  · exact ok.2.le

theorem numer_bound : NumerBound := by
  intro g q p i j hp plan fits loaded hj
  have rows : (g.row i).key.length+1 ≤ 19 := by
    have := fits.size
    omega
  have cols : (g.col j).key.length+1 ≤ 19 := by
    have := plan.size j hj
    omega
  have one (v : ℕ) (hv : v ≤ (g.col j).key.length) :
      pair g p i ((g.col j).x v) ((g.col j).y v) ≤ ((g.row i).key.length+1)*(cap*cap) := by
    have reads := plan.reads j hj v hv
    rw [pair]
    calc ∑ k ∈ range ((g.row i).key.length+1),
          inc g p i k ((g.col j).x v) * suf g p i ((g.row i).key.length-k) ((g.col j).y v)
        ≤ ∑ _k ∈ range ((g.row i).key.length+1), cap*cap :=
          sum_le_sum fun k hk ↦ Nat.mul_le_mul
            (end_le hp (loaded.small k (Nat.le_of_lt_succ (mem_range.mp hk)) _ reads.1).2.1)
            (end_le hp (loaded.small _ (Nat.sub_le _ _) _ reads.2).2.2)
      _ = ((g.row i).key.length+1)*(cap*cap) := by rw [sum_const,card_range,smul_eq_mul]
  rw [numer_eq plan hj]
  calc ∑ v ∈ range ((g.col j).key.length+1), pair g p i ((g.col j).x v) ((g.col j).y v)
      ≤ ∑ _v ∈ range ((g.col j).key.length+1), ((g.row i).key.length+1)*(cap*cap) :=
        sum_le_sum fun v hv ↦ one v (Nat.le_of_lt_succ (mem_range.mp hv))
    _ = ((g.col j).key.length+1)*(((g.row i).key.length+1)*(cap*cap)) := by
        rw [sum_const,card_range,smul_eq_mul]
    _ ≤ 19*(19*(cap*cap)) := Nat.mul_le_mul cols (Nat.mul_le_mul_right _ rows)
    _ = 361*(cap*cap) := by
        generalize cap*cap = c
        omega

end

end Domino.Checker.Direct.Chart.Whole
