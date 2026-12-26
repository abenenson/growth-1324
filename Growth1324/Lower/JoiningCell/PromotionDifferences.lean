module

public import Growth1324.Lower.JoiningCell.ForestSum

/-! # Mixed promotion differences on forests

A difference in one coordinate retains placements using the first gap.
If that coordinate is empty all placements survive. Taking the product
of the retained counts realizes both differences simultaneously.
-/
@[expose] public section
namespace Domino.Checker.Direct.Cuts
open Forest Finset Values
noncomputable section

variable {p q : Code} {g : ℕ} {r : ℝ}

theorem restrict_left (p : Code) (f : Forest) {i j k : ℕ} (h : i ≤ j) :
    place p f j k ≤ place p f i k := by
  induction f generalizing i j k with
  | nil => exact le_rfl
  | node c f ih _ =>
    rw [place,place]
    refine le_trans (sum_le_sum (s := Ico j (k+1)) fun v _ ↦ Nat.mul_le_mul_right _
      (ih (max_le_max_right _ h))) ?_
    exact sum_le_sum_of_subset (Ico_subset_Ico h le_rfl)

def omitted (p : Code) (f : Forest) :=
  if p.isEmpty then 0 else allAt (tail p) f

def hit (p : Code) (f : Forest) := allAt p f - omitted p f

theorem omitted_le (p : Code) (f : Forest) : omitted p f ≤ allAt p f := by
  unfold omitted
  split
  · exact Nat.zero_le _
  · rename_i h
    have ne : p ≠ [] := by simpa using h
    rw [tail,all_part _ _ (List.length_pos_iff.mpr ne) le_rfl]
    exact restrict_left p f (Nat.zero_le _)

theorem whole_tail (hp : Whole p) : Whole (tail p) := by
  by_cases h : p = []
  · subst p; exact whole_nil
  exact hp.drop (List.length_pos_iff.mpr h)

theorem promoted (hr : SmallRoot g r) (hp : Whole p) (hq : Whole q) :
    HasSum (fun f : Forest ↦ term g f (hit p f.mirror) (hit q f))
      ((solution g r).cross p q) := by
  let w := solution g r
  have x := series hr hp.1 hq
  have y : HasSum (fun f : Forest ↦ term g f (omitted p f.mirror) (allAt q f))
      (if p.isEmpty then 0 else w.total (tail p) q) := by
    unfold omitted
    by_cases h : p.isEmpty = true
    · simp [h,term]
    · simp only [ite_eq_right h]
      exact series hr (whole_tail hp).1 hq
  have z : HasSum (fun f : Forest ↦ term g f (allAt p f.mirror) (omitted q f))
      (if q.isEmpty then 0 else w.total p (tail q)) := by
    unfold omitted
    by_cases h : q.isEmpty = true
    · simp [h,term]
    · simp only [ite_eq_right h]
      exact series hr hp.1 (whole_tail hq)
  have t : HasSum (fun f : Forest ↦ term g f (omitted p f.mirror) (omitted q f))
      (if p.isEmpty || q.isEmpty then 0 else w.total (tail p) (tail q)) := by
    unfold omitted
    by_cases h : p.isEmpty = true
    · simp [h,term]
    by_cases e : q.isEmpty = true
    · simp [e,term]
    simp only [Bool.or_eq_true,ite_eq_right h,ite_eq_right e,ite_eq_right (not_or.mpr ⟨h,e⟩)]
    exact series hr (whole_tail hp).1 (whole_tail hq)
  convert ((x.add t).sub y).sub z using 1
  funext f
  simp only [term,hit,Nat.cast_sub (omitted_le _ _)]
  ring
  rfl

theorem cross_nonneg (hr : SmallRoot g r) (hp : Whole p) (hq : Whole q) :
    0 ≤ (solution g r).cross p q := by
  rw [← (promoted hr hp hq).tsum_eq]
  exact tsum_nonneg fun _ ↦ nonneg _ _ _ _

theorem delta_eq (hr : SmallRoot g r) (hp : Whole p) :
    (solution g r).delta g r p =
      (solution g r).cross p [] * unit / divisor g r false := by
  have hh := cross_nonneg hr hp whole_nil
  have hd : 0 < divisor g r false := by
    change 0 < (g:ℝ)-r
    linarith [hr.small,hr.pos]
  have hn := div_nonneg (mul_nonneg hh unit_pos.le) hd.le
  rw [Values.delta,← max_eq_right hn]
  apply congrArg (max 0)
  cases he : p.isEmpty <;> simp [cross,he,Values.alpha]; ring

theorem mixed_eq (hr : SmallRoot g r) (hp : Whole p) (hq : Whole q) :
    let w := solution g r
    let d := divisor g r false
    w.mixed g r p q / unit =
      w.cross p q / d + (w.cross p [] / d) * (w.cross q [] / d) := by
  dsimp only
  rw [Values.mixed,max_eq_right (cross_nonneg hr hp hq),delta_eq hr hp,delta_eq hr hq]
  have hu := unit_pos
  have hd : 0 < divisor g r false := by
    change 0 < (g:ℝ)-r
    linarith [hr.small,hr.pos]
  field_simp

end
end Domino.Checker.Direct.Cuts
