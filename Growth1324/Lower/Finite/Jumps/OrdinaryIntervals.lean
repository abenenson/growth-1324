module

public import Growth1324.Lower.Finite.Jumps.SingleAndPaired

/-! # Ordinary intervals in the positive expansion

With one empty side the same joint series computes the ordinary
path sum up to the constant for simultaneous ties. Evaluate the
series by the first root to recover the checker's path recursion.
The opposite root gives the last-step recursion for unpaid marks.
-/
@[expose] public section
namespace Domino.Checker.Direct.Cuts.Jump
open Finset Forest
noncomputable section

variable {p : Code} {g : ℕ} {r : ℝ}

def axis (z : ℝ) (p : Code) (f : Forest) := z^nodes f * (allAt p f : ℝ)

def suffix (p : Code) (j : ℕ) := part p j p.length
def available (p : Code) (j : ℕ) := part p (j-width p j) j

def run (z d : ℝ) (p : Code) := paths z d p.length p

theorem axis_sum (hr : SmallRoot g r) (hp : Normal p) :
    HasSum (axis (rate g) p) (joint (rate g) p []) := by
  apply reflect.hasSum_iff.mp
  apply (joint_sum hr hp whole_nil).summable.hasSum.congr_fun
  intro f
  change axis _ _ f.mirror = _
  rw [axis,nodes_mirror,show allAt [] f = 1 from (end_zero _ f).2]
  simp

theorem axis_rec (hr : SmallRoot g r) (hp : Normal p) :
    joint (rate g) p [] = 1 + rate g * ∑ j ∈ range (p.length+1),
      joint (rate g) (available p j) [] * joint (rate g) (suffix p j) [] := by
  apply (axis_sum hr hp).unique
  apply roots.hasSum_iff.mp
  apply HasSum.sum
  · have e : (axis (rate g) p ∘ roots) ∘ Sum.inl = (fun _ : Unit ↦ (1:ℝ)) := by
      funext u
      change axis (rate g) p .nil = 1
      simp [axis,nodes,allAt,place]
    rw [e]
    simp
  · have h : HasSum
        (fun a : Forest × Forest ↦ ∑ j ∈ range (p.length+1),
          axis (rate g) (available p j) a.1 * axis (rate g) (suffix p j) a.2)
        (∑ j ∈ range (p.length+1), joint (rate g) (available p j) [] *
          joint (rate g) (suffix p j) []) := by
      refine hasSum_sum fun j _ ↦ ?_
      have A := axis_sum hr (show Normal (available p j) from normal_part ..)
      have B := axis_sum hr (show Normal (suffix p j) from normal_part ..)
      exact A.mul B (A.summable.mul_of_nonneg B.summable
        (fun _ ↦ by unfold axis rate; positivity) (fun _ ↦ by unfold axis rate; positivity))
    apply (h.mul_left _).congr_fun
    rintro ⟨c,f⟩
    change axis _ _ (.node c f) = _
    simp only [axis,nodes,all_node,pow_succ,pow_add,Nat.cast_sum,Nat.cast_mul,mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    unfold available suffix
    ring

theorem positive (hr : SmallRoot g r) : 0 < rate g ∧ 0 < den g r :=
  ⟨div_pos unit_pos (by linarith [hr.pos,hr.small]),div_pos (den_pos hr) unit_pos⟩

theorem axis_strict (hr : SmallRoot g r) (hp : Normal p) :
    joint (rate g) p [] =
      (rate g)⁻¹ / den g r + ∑ j ∈ range p.length,
        joint (rate g) (available p (j+1)) [] / den g r *
          joint (rate g) (suffix p (j+1)) [] := by
  have e := axis_rec hr hp
  have h : available p 0 = [] := List.length_eq_zero_iff.mp (by simp [available,length_part])
  rw [sum_range_succ',h,show suffix p 0 = p from hp.full] at e
  obtain ⟨hz,hd⟩ := positive hr
  simp only [div_mul_eq_mul_div,← sum_div,← add_div]
  rw [eq_div_iff hd.ne',den_eq hr]
  field_simp
  linarith only [e]

private theorem range_sum (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ]; simp

theorem path_formula (hr : SmallRoot g r) (hp : Normal p) {k : ℕ} (hk : p.length ≤ k) :
    joint (rate g) p [] =
      ((rate g)⁻¹ / den g r) * paths (rate g) (den g r) k p := by
  induction k generalizing p with
  | zero =>
    rw [axis_strict hr hp,paths,show p.length = 0 by omega]
    simp
  | succ k ih =>
    rw [axis_strict hr hp,paths,range_sum,mul_add,mul_one,mul_sum]
    congr 1
    refine sum_congr rfl fun j hj ↦ ?_
    have h := mem_range.mp hj
    have len : (suffix p (j+1)).length ≤ k := by rw [suffix,length_part]; omega
    rw [ih (p := suffix p (j+1)) (normal_part ..) len]
    exact mul_left_comm ..

theorem axis_run (hr : SmallRoot g r) (hp : Normal p) :
    joint (rate g) p [] =
      ((rate g)⁻¹ / den g r) * run (rate g) (den g r) p :=
  path_formula hr hp le_rfl

theorem stable (hr : SmallRoot g r) (hp : Normal p) {k : ℕ} (hk : p.length ≤ k) :
    paths (rate g) (den g r) k p = run (rate g) (den g r) p := by
  obtain ⟨hz,hd⟩ := positive hr
  exact mul_left_cancel₀ (div_pos (inv_pos.mpr hz) hd).ne'
    ((path_formula hr hp hk).symm.trans (axis_run hr hp))

theorem last_run (hr : SmallRoot g r) (hp : Normal p) :
    run (rate g) (den g r) p = 1 + ∑ t ∈ jumps p,
      single (rate g) (den g r) p t * run (rate g) (den g r) (before p t) := by
  obtain ⟨hz,hd⟩ := positive hr
  apply mul_left_cancel₀ (div_pos (inv_pos.mpr hz) hd).ne'
  rw [← axis_run hr hp,joint_flip,first_eq hr whole_nil hp,pending,left,both,right]
  have nil : jumps [] = ∅ := by ext t; simp [jumps,starts]; split <;> simp_all
  rw [nil,sum_empty,sum_empty,add_zero,add_zero,mul_add,mul_one,mul_sum]
  congr 1
  refine sum_congr rfl fun y _ ↦ ?_
  rw [joint_flip,axis_run hr (show Normal (before p y) from hp.take _),mul_left_comm]

theorem collect (hr : SmallRoot g r) {j : ℕ} (hj : j ≤ p.length) :
    (∑ i ∈ Ico (j-width p j) (j+1), retained (rate g) (part p i j) []) =
      joint (rate g) (available p j) [] := by
  have h : HasSum (fun f ↦ ∑ i ∈ Ico (j-width p j) (j+1), piece (rate g) (part p i j) [] f)
      (∑ i ∈ Ico (j-width p j) (j+1), retained (rate g) (part p i j) []) := by
    refine hasSum_sum fun i hi ↦ piece_sum hr (whole_part p ?_ hj ?_) whole_nil
    all_goals rw [mem_Ico] at hi; omega
  apply h.unique
  apply (axis_sum hr (show Normal (available p j) from normal_part ..)).congr_fun
  intro f
  simp only [piece,tie,Nat.cast_one,mul_one,← mul_sum,← Nat.cast_sum,axis,available]
  rw [increments f (Nat.sub_le ..) hj,all_part _ _ (Nat.sub_le ..) hj]

theorem first_run (hr : SmallRoot g r) (hp : Normal p) :
    run (rate g) (den g r) p = 1 + ∑ t ∈ jumps p,
      single (rate g) (den g r) p t * run (rate g) (den g r) (rest p t) := by
  rw [← stable hr hp (Nat.le_succ p.length),paths,range_sum,jumps,sum_sigma,sum_range_succ']
  simp only [starts,ite_true,sum_empty,add_zero]
  congr 1
  refine sum_congr rfl fun i hi ↦ ?_
  have h : i+1 ≤ p.length := mem_range.mp hi
  simp only [single,label,rest,ite_eq_right (Nat.succ_ne_zero i),← sum_mul,← sum_div,
    collect hr h,available]
  rw [stable hr (normal_part ..) (by rw [length_part]; omega)]

end
end Domino.Checker.Direct.Cuts.Jump
