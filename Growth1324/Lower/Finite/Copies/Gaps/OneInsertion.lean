module

public import Growth1324.Lower.Finite.Copies.Gaps.InsertedGapSeries

/-! # One inserted interior gap in the paired price

A cut before the new gap embeds its prefix and gains in the path weight of
the suffix. A cut after it gains in the prefix. The factor is `C` for every
interior gap, and `1/(2-C)` when the next gap of the served code has width
at least one. The partner is any whole code, including the empty one.
-/
@[expose] public section
namespace Domino.Checker.Direct.Cuts.GapStep
open Forest Finset
noncomputable section

variable {g : ℕ} {r C d : ℝ} {c p q : Code} {l m e : ℕ}

/-! ### The constants of the kernel -/

/-- The series `C` of all forests in one gap. -/
def cat (r : ℝ) : ℝ := r / unit

theorem root_pos (hr : SmallRoot g r) : (0:ℝ) < g := by linarith [hr.pos,hr.small]

theorem cat_root (hr : SmallRoot g r) : Root (rate g) (cat r) := by
  have hu := unit_pos
  have hg := root_pos hr
  have q0 : 0 ≤ r*r/g := div_nonneg (mul_self_nonneg r) hg.le
  refine ⟨rate_nn g,?_,?_,?_⟩
  · have s : rate g * cat r^2 = r*r/g/unit := by
      unfold rate cat
      field_simp
    rw [s,cat]
    nth_rewrite 1 [hr.eqn]
    rw [add_div,div_self hu.ne']
  · rw [cat,le_div_iff₀ hu]
    linarith [hr.eqn]
  · rw [cat,div_lt_iff₀ hu]
    have s : r*r/g < r/2 := by
      rw [div_lt_div_iff₀ hg two_pos]
      nlinarith [mul_lt_mul_of_pos_left hr.small hr.pos]
    linarith [hr.eqn]

/-- `C` is the joint series of two empty codes. -/
theorem cat_joint (hr : SmallRoot g r) : joint (rate g) [] [] = cat r := by
  rw [joint,(joint_sum hr whole_nil.1 whole_nil).tsum_eq,(Values.solves g r).init,cat]

theorem den_cat (hr : SmallRoot g r) : den g r * (cat r - 1) = cat r := by
  have hu := unit_pos
  have hg := root_pos hr
  have s : r*g = unit*g + r*r := by
    have t := congrArg (· * (g:ℝ)) hr.eqn
    simp only [add_mul,div_mul_cancel₀ _ hg.ne'] at t
    exact t
  change ((g:ℝ)-r)/unit * (r/unit - 1) = r/unit
  field_simp
  linear_combination s

theorem den_gt (hr : SmallRoot g r) : 0 < den g r := div_pos (den_pos hr) unit_pos

/-! ### Series of one interval -/

/-- The joint series of the gaps `[l,m]` of `p` against the empty code. -/
def arc (z : ℝ) (p : Code) (l m : ℕ) := row (ker z p []) l m 0 0

theorem arc_nn (g : ℕ) (p : Code) (l m : ℕ) : 0 ≤ arc (rate g) p l m :=
  row_nn (ker_nn (rate_nn g)) _ _ _ _

theorem arc_anti (g : ℕ) (p : Code) {l l' : ℕ} (m : ℕ) (h : l' ≤ l) :
    arc (rate g) p l m ≤ arc (rate g) p l' m :=
  sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico h le_rfl) fun _ _ _ ↦
    ker_nn (rate_nn g) _ _ _ _

private theorem meet_nil (F : Forest) : meet [] F 0 0 = 1 := by
  have one (f : ℕ → ℕ) (a : ℕ) : ∑ v ∈ Ico a (a+1), f v = f a := by simp
  exact ((one _ 0).symm.trans (place_meet [] F (le_refl 0)).symm).trans (end_zero _ _).2

theorem joint_arc (hr : SmallRoot g r) (hp : Normal p) (lm : l ≤ m) (hm : m ≤ p.length) :
    joint (rate g) (part p l m) [] = arc (rate g) p l m := by
  refine (turn.tsum_eq fun F ↦
    rate g^nodes F * (allAt (part p l m) F.mirror:ℝ) * allAt [] F).symm.trans ?_
  unfold arc row ker
  rw [← Summable.tsum_finsetSum fun v _ ↦ cell_summable hr hp whole_nil hm (Nat.zero_le _)]
  refine tsum_congr fun F ↦ ?_
  change rate g^nodes F.mirror * (allAt (part p l m) F.mirror.mirror:ℝ) *
    (place [] F.mirror 0 0:ℝ) = _
  rw [nodes_mirror,mirror_mirror,all_part _ _ lm hm,(end_zero _ _).2,Nat.cast_one,mul_one,
    place_touch p F lm,Nat.cast_sum,mul_sum]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [cell,meet_nil,Nat.cast_one,mul_one]

theorem arc_embed (hr : SmallRoot g r) (h : Slot e c p) (hc : Normal c) (hp : Normal p)
    (hm : m ≤ c.length) {l' : ℕ} (hl : l' ≤ skip e l) :
    arc (rate g) c l m ≤ arc (rate g) p l' (skip e m) :=
  ker_row_embed hr h hc hp whole_nil hm (Nat.zero_le _) hl

theorem arc_gain (hr : SmallRoot g r) (h : Slot e c p) (hc : Normal c) (hp : Normal p)
    (le : l ≤ e) (em : e ≤ m) (hm : m ≤ c.length) :
    factor (cat r) p e * arc (rate g) c l m ≤ arc (rate g) p l (m+1) :=
  ker_row_gain hr (cat_root hr) h hc hp whole_nil le em hm le_rfl (Nat.zero_le _)

theorem arc_ge (hr : SmallRoot g r) (hp : Normal p) (lm : l ≤ m) (hm : m ≤ p.length) :
    cat r ≤ arc (rate g) p l m := by
  refine (diag (q := []) (t := 0) (cat_root hr) (ker_nn (rate_nn g))
    (ker_super hr hp whole_nil) hm (Nat.zero_le _)).trans ?_
  exact single_le_sum (f := fun v ↦ ker (rate g) p [] v m 0 0)
    (fun _ _ ↦ ker_nn (rate_nn g) _ _ _ _) (mem_Ico.mpr ⟨lm,Nat.lt_succ_self _⟩)

theorem arc_full (hr : SmallRoot g r) (hp : Normal p) (hw : 1 ≤ width p (e+1))
    (he : e+1 ≤ p.length) : cat r ≤ (2-cat r) * arc (rate g) p e (e+1) := by
  have R := cat_root hr
  have a := pair_cell (q := []) (t := 0) R (ker_nn (rate_nn g))
    (ker_super hr hp whole_nil) hw he (Nat.zero_le _)
  have b := diag (q := []) (t := 0) R (ker_nn (rate_nn g))
    (ker_super hr hp whole_nil) he (Nat.zero_le _)
  have s : arc (rate g) p e (e+1) = ker (rate g) p [] e (e+1) 0 0 +
      row (ker (rate g) p []) (e+1) (e+1) 0 0 := sum_eq_sum_Ico_succ_bot (by omega) _
  rw [s,row_self,mul_add]
  have t := mul_le_mul_of_nonneg_left b R.gap.le
  linarith

/-- A stop contributes at least `C-1` on any valid interval of a normal code at a small root. -/
theorem stop_ge (hr : SmallRoot g r) (hp : Normal p) (lm : l ≤ m) (hm : m ≤ p.length) :
    cat r - 1 ≤ arc (rate g) p l m / den g r := by
  rw [le_div_iff₀ (den_gt hr),mul_comm,den_cat hr]
  exact arc_ge hr hp lm hm

/-- One extra step from the new gap to its neighbour pays for the factor. -/
theorem factor_le (hr : SmallRoot g r) (hp : Normal p) (he : e+1 ≤ p.length) :
    factor (cat r) p e ≤ 1 + arc (rate g) p (max e (low p (e+1))) (e+1) / den g r := by
  have R := cat_root hr
  unfold factor
  split
  · rename_i hw
    have lo : max e (low p (e+1)) = e := by
      unfold low
      omega
    have t := arc_full hr hp hw he
    rw [lo,inv_le_iff_one_le_mul₀' R.gap,mul_add,mul_one,← mul_div_assoc]
    have s : cat r - 1 ≤ (2-cat r) * arc (rate g) p e (e+1) / den g r := by
      rw [le_div_iff₀ (den_gt hr),mul_comm,den_cat hr]
      exact t
    linarith
  · have t := stop_ge hr hp (max_le (Nat.le_succ e) (low_le p (e+1))) he
    linarith

/-! ### Path weights as a sum over the next stop -/

theorem code_ext {a b : Code} (h : a.length = b.length)
    (w : ∀ j ≤ a.length, width a j = width b j) : a = b := by
  refine List.ext_getElem h fun n hn hm ↦ ?_
  have t := w (n+1) hn
  simpa [width,hn,hm] using t

theorem part_part (p : Code) {l n a b : ℕ} (hl : l ≤ n) (hn : n ≤ p.length)
    (ha : a ≤ b) (hb : b ≤ n-l) : part (part p l n) a b = part p (l+a) (l+b) := by
  have len : (part (part p l n) a b).length = (part p (l+a) (l+b)).length := by
    rw [length_part,length_part,length_part]
    omega
  refine code_ext len fun j hj ↦ ?_
  rw [length_part] at hj
  have h : j ≤ b-a := hj.trans (min_le_left _ _)
  rw [width_part _ _ _ _ h,width_part _ _ _ _ (by omega),width_part _ _ _ _ (by omega),
    Nat.add_assoc l a j]
  omega

theorem paths_fuel (z d : ℝ) (k : ℕ) : ∀ (n : ℕ) (P : Code), P.length ≤ k → P.length ≤ n →
    paths z d k P = paths z d n P := by
  induction k with
  | zero =>
    intro n P h _
    have e : P = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp h)
    subst e
    cases n <;> simp [paths]
  | succ k ih =>
    intro n P h h'
    cases n with
    | zero =>
      have e : P = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp h')
      subst e
      simp [paths]
    | succ n =>
      rw [paths,paths]
      refine congrArg (fun l : List ℝ ↦ 1 + l.sum) (List.map_congr_left fun i hi ↦ ?_)
      have := List.mem_range.mp hi
      rw [ih n _ (by rw [length_part]; omega) (by rw [length_part]; omega)]

private theorem range_sum (n : ℕ) (A : ℕ → ℝ) :
    ((List.range n).map A).sum = ∑ i ∈ range n, A i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ]; simp

/-- The path weight of the suffix from gap `l`. -/
def tour (z d : ℝ) (p : Code) (l : ℕ) := paths z d p.length (part p l p.length)

theorem tour_eq (hr : SmallRoot g r) (hp : Normal p) (hl : l ≤ p.length) (d : ℝ) :
    tour (rate g) d p l = 1 + ∑ j ∈ Ico (l+1) (p.length+1),
      arc (rate g) p (max l (low p j)) j / d * tour (rate g) d p j := by
  have L : (part p l p.length).length = p.length-l := by rw [length_part,min_self]
  unfold tour
  rw [paths_fuel (rate g) d p.length (p.length+1) (part p l p.length) (by omega) (by omega),
    paths,range_sum,L,sum_Ico_eq_sum_range,Nat.add_sub_add_right]
  refine congrArg (1 + ·) (sum_congr rfl fun i hi ↦ ?_)
  have hi := mem_range.mp hi
  have w : width (part p l p.length) (i+1) = min (width p (l+(i+1))) (i+1) :=
    width_part _ _ _ _ (by omega)
  have s : l+(i+1) = l+1+i := by omega
  rw [part_part p hl le_rfl (Nat.sub_le _ _) (by omega),
    part_part p hl le_rfl (by omega) le_rfl,Nat.add_sub_of_le hl,w,s]
  have t : l+(i+1-min (width p (l+1+i)) (i+1)) = max l (low p (l+1+i)) := by
    unfold low
    omega
  rw [t,joint_arc hr hp (max_le (by omega) (low_le _ _)) (by omega)]

theorem tour_nn (hr : SmallRoot g r) (hp : Normal p) (l : ℕ) (hl : l ≤ p.length) :
    0 ≤ tour (rate g) (den g r) p l := by
  induction n : p.length-l using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    rw [tour_eq hr hp hl]
    refine add_nonneg zero_le_one (sum_nonneg fun j hj ↦ ?_)
    obtain ⟨a,b⟩ := mem_Ico.mp hj
    exact mul_nonneg (div_nonneg (arc_nn _ _ _ _) (den_gt hr).le)
      (ih (p.length-j) (by omega) j (by omega) rfl)

/-- Path weights grow along the embedding of gaps. -/
theorem tour_embed (hr : SmallRoot g r) (h : Slot e c p) (hc : Normal c) (hp : Normal p)
    (l : ℕ) (hl : l ≤ c.length) :
    tour (rate g) (den g r) c l ≤ tour (rate g) (den g r) p (skip e l) := by
  have d0 := (den_gt hr).le
  have mono := (skip_strict e).monotone
  induction n : c.length-l using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    rw [tour_eq hr hc hl,tour_eq hr hp (h.within hl)]
    refine add_le_add le_rfl (inject (skip_strict e).injective (fun j hj ↦ ?_) (fun j hj ↦ ?_)
      fun j hj ↦ mul_nonneg (div_nonneg (arc_nn _ _ _ _) d0)
        (tour_nn hr hp j (Nat.le_of_lt_succ (mem_Ico.mp hj).2)))
    · obtain ⟨a,b⟩ := mem_Ico.mp hj
      exact mem_Ico.mpr ⟨skip_strict e a,Nat.lt_succ_of_le (h.within (Nat.le_of_lt_succ b))⟩
    · obtain ⟨a,b⟩ := mem_Ico.mp hj
      have jc := Nat.le_of_lt_succ b
      refine mul_le_mul (div_le_div_of_nonneg_right (arc_embed hr h hc hp jc (max_le
        (mono (le_max_left _ _)) ((h.loose j jc).trans (mono (le_max_right _ _))))) d0)
        (ih (c.length-j) (by omega) j jc rfl) (tour_nn hr hc j jc)
        (div_nonneg (arc_nn _ _ _ _) d0)

/-- Starting at the new gap gains the factor over starting at its neighbour. -/
theorem tour_new (hr : SmallRoot g r) (hp : Normal p) (he : e+1 ≤ p.length) :
    factor (cat r) p e * tour (rate g) (den g r) p (e+1) ≤ tour (rate g) (den g r) p e := by
  have d0 := (den_gt hr).le
  have t0 := tour_nn hr hp (e+1) he
  refine (mul_le_mul_of_nonneg_right (factor_le hr hp he) t0).trans ?_
  rw [add_mul,one_mul,tour_eq hr hp (Nat.le_of_succ_le he),
    sum_eq_sum_Ico_succ_bot (Nat.succ_lt_succ he)]
  nth_rewrite 1 [tour_eq hr hp he]
  have s : ∑ j ∈ Ico (e+1+1) (p.length+1), arc (rate g) p (max (e+1) (low p j)) j / den g r *
        tour (rate g) (den g r) p j ≤
      ∑ j ∈ Ico (e+1+1) (p.length+1), arc (rate g) p (max e (low p j)) j / den g r *
        tour (rate g) (den g r) p j :=
    sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (arc_anti g p j (max_le_max_right _ (Nat.le_succ e))) d0)
      (tour_nn hr hp j (Nat.le_of_lt_succ (mem_Ico.mp hj).2))
  linarith

/-- The stops that jump over the new gap without reaching it. -/
private def far (z d : ℝ) (p : Code) (e j : ℕ) :=
  if low p j ≤ e then 0 else arc z p (low p j) j / d * tour z d p j

private theorem far_le (hr : SmallRoot g r) (hp : Normal p) {i j : ℕ} (hi : i ≤ e+1)
    (hj : j ≤ p.length) : far (rate g) (den g r) p e j ≤
      arc (rate g) p (max i (low p j)) j / den g r * tour (rate g) (den g r) p j := by
  unfold far
  split
  · exact mul_nonneg (div_nonneg (arc_nn _ _ _ _) (den_gt hr).le) (tour_nn hr hp j hj)
  · rw [max_eq_right (by omega)]

/-- What the far stops lose is paid by one stop at the new gap. -/
private theorem far_paid (hr : SmallRoot g r) (hp : Normal p) (he : e+1 ≤ p.length) :
    (factor (cat r) p e - 1) *
        (1 + ∑ j ∈ Ico (e+1) (p.length+1), far (rate g) (den g r) p e j) ≤
      (cat r - 1) * tour (rate g) (den g r) p e := by
  have R := cat_root hr
  have c0 : 0 ≤ cat r - 1 := sub_nonneg.mpr R.one
  by_cases hw : 1 ≤ width p (e+1)
  · have f : factor (cat r) p e = (2-cat r)⁻¹ := ite_eq_left hw
    have s : 1 + ∑ j ∈ Ico (e+1) (p.length+1), far (rate g) (den g r) p e j ≤
        tour (rate g) (den g r) p (e+1) := by
      have z : far (rate g) (den g r) p e (e+1) = 0 := ite_eq_left (by
        unfold low
        omega)
      rw [tour_eq hr hp he,sum_eq_sum_Ico_succ_bot (Nat.succ_lt_succ he),z,zero_add]
      exact add_le_add le_rfl (sum_le_sum fun j hj ↦
        far_le hr hp le_rfl (Nat.le_of_lt_succ (mem_Ico.mp hj).2))
    have t := (mul_le_mul_of_nonneg_left s (R.factor_nn p e)).trans (tour_new hr hp he)
    have u : factor (cat r) p e - 1 = (cat r - 1) * factor (cat r) p e := by
      rw [f]
      have := R.gap.ne'
      field_simp
      ring
    rw [u,mul_assoc]
    exact mul_le_mul_of_nonneg_left t c0
  · have f : factor (cat r) p e = cat r := ite_eq_right hw
    rw [f]
    refine mul_le_mul_of_nonneg_left ?_ c0
    rw [tour_eq hr hp (Nat.le_of_succ_le he)]
    exact add_le_add le_rfl (sum_le_sum fun j hj ↦
      far_le hr hp (Nat.le_succ e) (Nat.le_of_lt_succ (mem_Ico.mp hj).2))

/-- Suffixes that contain the new gap in their interior gain the factor. -/
theorem tour_gain (hr : SmallRoot g r) (h : Slot e c p) (ec : e ≤ c.length) (hc : Normal c)
    (hp : Normal p) (l : ℕ) (le : l < e) :
    factor (cat r) p e * tour (rate g) (den g r) c l ≤ tour (rate g) (den g r) p l := by
  have R := cat_root hr
  have d0 := (den_gt hr).le
  have f0 := R.factor_nn p e
  have f1 : 0 ≤ factor (cat r) p e - 1 := sub_nonneg.mpr (R.one.trans (R.le_factor p e))
  have size : p.length = c.length+1 := h.size.trans (skip_ge ec)
  have he : e+1 ≤ p.length := by omega
  induction n : e-l using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    set f := factor (cat r) p e with hf
    set A := fun j ↦ arc (rate g) c (max l (low c j)) j / den g r *
      tour (rate g) (den g r) c j with hA
    set B := fun j ↦ arc (rate g) p (max l (low p j)) j / den g r *
      tour (rate g) (den g r) p j with hB
    set T := fun j ↦ far (rate g) (den g r) p e j with hT
    have near : ∑ j ∈ Ico (l+1) e, f * A j ≤ ∑ j ∈ Ico (l+1) e, B j := by
      refine sum_le_sum fun j hj ↦ ?_
      obtain ⟨a,b⟩ := mem_Ico.mp hj
      have jc : j ≤ c.length := b.le.trans ec
      have reach := h.loose j jc
      have lj := low_le c j
      rw [skip_lt b,skip_lt (lj.trans_lt b)] at reach
      have t := arc_embed (l := max l (low c j)) hr h hc hp jc
        (l' := max l (low p j)) (by
          rw [skip_lt (max_lt le (lj.trans_lt b))]
          exact max_le_max_left l reach)
      rw [skip_lt b] at t
      rw [hA,hB,mul_left_comm]
      exact mul_le_mul (div_le_div_of_nonneg_right t d0) (ih (e-j) (by omega) j b rfl)
        (mul_nonneg f0 (tour_nn hr hc j jc)) (div_nonneg (arc_nn _ _ _ _) d0)
    have over : ∑ j ∈ Ico e (c.length+1), f * A j ≤
        ∑ j ∈ Ico e (c.length+1), (B (j+1) + (f-1) * T (j+1)) := by
      refine sum_le_sum fun j hj ↦ ?_
      obtain ⟨a,b⟩ := mem_Ico.mp hj
      have jc := Nat.le_of_lt_succ b
      have jp : j+1 ≤ p.length := by omega
      have reach := h.loose j jc
      rw [skip_ge a] at reach
      have next := tour_embed hr h hc hp j jc
      rw [skip_ge a] at next
      have t0 := tour_nn hr hc j jc
      by_cases s : low p (j+1) ≤ e
      · have z : T (j+1) = 0 := ite_eq_left s
        rw [z,mul_zero,add_zero,hA,hB]
        have up : max l (low p (j+1)) ≤ min (max l (low c j)) e := by
          unfold skip at reach
          split at reach <;> omega
        have t : f * arc (rate g) c (max l (low c j)) j ≤
            arc (rate g) p (max l (low p (j+1))) (j+1) :=
          (mul_le_mul_of_nonneg_left (arc_anti g c j (min_le_left _ e)) f0).trans
            ((arc_gain hr h hc hp (min_le_right _ _) a jc).trans (arc_anti g p (j+1) up))
        change f * (_ / _ * _) ≤ _
        rw [← mul_assoc,← mul_div_assoc]
        exact mul_le_mul (div_le_div_of_nonneg_right t d0) next t0
          (div_nonneg (arc_nn _ _ _ _) d0)
      · have z : T (j+1) = B (j+1) := by
          change far (rate g) (den g r) p e (j+1) =
            arc (rate g) p (max l (low p (j+1))) (j+1) / den g r *
              tour (rate g) (den g r) p (j+1)
          rw [far,ite_eq_right s,max_eq_right (by omega)]
        have t : A j ≤ B (j+1) := by
          rw [hA,hB]
          refine mul_le_mul (div_le_div_of_nonneg_right ?_ d0) next t0
            (div_nonneg (arc_nn _ _ _ _) d0)
          have t := arc_embed (l := max l (low c j)) hr h hc hp jc
            (l' := max l (low p (j+1))) (max_le
              ((le_skip e l).trans ((skip_strict e).monotone (le_max_left _ _)))
              (reach.trans ((skip_strict e).monotone (le_max_right _ _))))
          rwa [skip_ge a] at t
        rw [z]
        have := mul_le_mul_of_nonneg_left t f0
        linarith
    have paid : (f-1) * (1 + ∑ j ∈ Ico (e+1) (p.length+1), T j) ≤ B e := by
      refine (far_paid hr hp he).trans (mul_le_mul_of_nonneg_right (stop_ge hr hp
        (max_le le.le (low_le p e)) (Nat.le_of_succ_le he)) ?_)
      exact tour_nn hr hp e (Nat.le_of_succ_le he)
    have cs : tour (rate g) (den g r) c l =
        1 + (∑ j ∈ Ico (l+1) e, A j + ∑ j ∈ Ico e (c.length+1), A j) := by
      rw [tour_eq hr hc (le.le.trans ec),sum_Ico_consecutive A le (by omega)]
    have ps : tour (rate g) (den g r) p l =
        1 + (∑ j ∈ Ico (l+1) e, B j + (B e + ∑ j ∈ Ico (e+1) (p.length+1), B j)) := by
      rw [← sum_eq_sum_Ico_succ_bot (by omega) B,sum_Ico_consecutive B le (by omega),
        tour_eq hr hp (by omega)]
    have shift (F : ℕ → ℝ) : ∑ j ∈ Ico e (c.length+1), F (j+1) =
        ∑ j ∈ Ico (e+1) (p.length+1), F j := by
      rw [sum_Ico_add' F e (c.length+1) 1,size]
    rw [← mul_sum _ A,sum_add_distrib,← mul_sum _ (fun j ↦ T (j+1)),shift B,shift T] at over
    rw [← mul_sum] at near
    rw [cs,ps]
    linarith

/-- The same bound with the new gap itself allowed as the starting point. -/
theorem tour_step (hr : SmallRoot g r) (h : Slot e c p) (ec : e ≤ c.length) (hc : Normal c)
    (hp : Normal p) (le : l ≤ e) :
    factor (cat r) p e * tour (rate g) (den g r) c l ≤ tour (rate g) (den g r) p l := by
  rcases Nat.lt_or_eq_of_le le with lt|eq
  · exact tour_gain hr h ec hc hp l lt
  subst eq
  have t := tour_embed hr h hc hp l ec
  rw [skip_ge le_rfl] at t
  have size : p.length = c.length+1 := h.size.trans (skip_ge ec)
  exact (mul_le_mul_of_nonneg_left t ((cat_root hr).factor_nn p l)).trans
    (tour_new hr hp (by omega))

/-! ### Root cuts -/

theorem width_le (hp : Normal p) {j : ℕ} (hj : j ≤ p.length) : width p j ≤ j := by
  have h := width_part p 0 p.length j (by omega)
  rw [hp.full,Nat.zero_add] at h
  omega

theorem width_take (a : Code) {n j : ℕ} (hj : j ≤ n) : width (a.take n) j = width a j := by
  cases j with
  | zero => rfl
  | succ j => simp [width,List.getElem?_take_of_lt (show j < n from hj)]

theorem Slot.take (h : Slot e c p) {i : ℕ} (hi : i ≤ c.length) :
    Slot e (c.take i) (p.take (skip e i)) := by
  have l1 : (c.take i).length = i := by rw [List.length_take,min_eq_left hi]
  have l2 : (p.take (skip e i)).length = skip e i := by
    rw [List.length_take,min_eq_left (h.within hi)]
  refine ⟨by rw [l1,l2],fun j hj ↦ ?_⟩
  rw [l1] at hj
  unfold low
  rw [width_take p ((skip_strict e).monotone hj),width_take c hj]
  exact h.loose j (hj.trans hi)

/-- Complete root cuts go to complete root cuts, because gap zero is kept. -/
theorem Slot.root (h : Slot e c p) (e0 : 0 < e) (hp : Normal p) {i : ℕ} (hi : i ≤ c.length)
    (w : width c i = i) : width p (skip e i) = skip e i := by
  have b := h.loose i hi
  have z : low c i = 0 := by
    unfold low
    omega
  rw [z,skip_lt e0] at b
  have t := width_le hp (h.within hi)
  unfold low at b
  omega

def roots (p : Code) := (range (p.length+1)).filter fun j ↦ width p j = j

theorem mem_roots {i : ℕ} : i ∈ roots p ↔ i ≤ p.length ∧ width p i = i := by
  rw [roots,mem_filter,mem_range,Nat.lt_succ_iff]

theorem act_sum (z d : ℝ) (p : Code) (F : Code → ℝ) :
    act z d p F = ∑ i ∈ roots p, tour z d p (max 1 i) * F (p.take i) := by
  have s (l : List ℕ) (P : ℕ → Bool) (A : ℕ → ℝ) :
      ((l.filter P).map A).sum = (l.map fun i ↦ if P i then A i else 0).sum := by
    induction l with
    | nil => rfl
    | cons i l ih => cases e : P i <;> simp [e,ih]
  unfold act roots tour
  rw [s,range_sum,sum_filter]
  exact sum_congr rfl fun i _ ↦ by simp only [beq_iff_eq]

theorem one_cut (hr : SmallRoot g r) (hp : Normal p) {i : ℕ} (hi : i ≤ p.length) :
    0 ≤ tour (rate g) (den g r) p (max 1 i) := by
  rcases Nat.lt_or_ge p.length 1 with h|h
  · have e : p = [] := List.length_eq_zero_iff.mp (by omega)
    subst e
    exact zero_le_one
  · exact tour_nn hr hp _ (max_le h hi)

/-- The action of the longer code dominates, one factor per cut. -/
theorem act_step (hr : SmallRoot g r) (h : Slot e c p) (e0 : 0 < e) (ec : e ≤ c.length)
    (hc : Normal c) (hp : Normal p) {F G : Code → ℝ} (hF : ∀ x, 0 ≤ F x) (hG : ∀ x, 0 ≤ G x)
    (lo : ∀ i < e, width c i = i → F (c.take i) ≤ G (p.take i))
    (hi : ∀ i, e ≤ i → i ≤ c.length → width c i = i →
      factor (cat r) p e * F (c.take i) ≤ G (p.take (i+1))) :
    factor (cat r) p e * act (rate g) (den g r) c F ≤ act (rate g) (den g r) p G := by
  have f0 := (cat_root hr).factor_nn p e
  rw [act_sum,act_sum,mul_sum]
  refine inject (skip_strict e).injective (fun i hi ↦ ?_) (fun i hi' ↦ ?_) fun i hi ↦
    mul_nonneg (one_cut hr hp (mem_roots.mp hi).1) (hG _)
  · obtain ⟨a,w⟩ := mem_roots.mp hi
    exact mem_roots.mpr ⟨h.within a,h.root e0 hp a w⟩
  obtain ⟨a,w⟩ := mem_roots.mp hi'
  rcases Nat.lt_or_ge i e with s|s
  · rw [skip_lt s,← mul_assoc]
    exact mul_le_mul (tour_step hr h ec hc hp (max_le e0 s.le)) (lo i s w) (hF _)
      (one_cut hr hp ((s.le.trans ec).trans ((le_skip e _).trans (h.within le_rfl))))
  · have t := tour_embed hr h hc hp i a
    rw [skip_ge s] at t ⊢
    rw [max_eq_right (e0.trans_le s),max_eq_right (Nat.le_add_left 1 i),mul_left_comm]
    exact mul_le_mul t (hi i s a w) (mul_nonneg f0 (hF _))
      (tour_nn hr hp _ ((skip_ge s).symm.trans_le (h.within a)))

/-- A bound at every cut of one code passes to the action. -/
theorem act_same (hr : SmallRoot g r) (hq : Normal q) (f : ℝ) {F G : Code → ℝ}
    (h : ∀ j ≤ q.length, width q j = j → f * F (q.take j) ≤ G (q.take j)) :
    f * act (rate g) (den g r) q F ≤ act (rate g) (den g r) q G := by
  rw [act_sum,act_sum,mul_sum]
  refine sum_le_sum fun j hj ↦ ?_
  obtain ⟨a,w⟩ := mem_roots.mp hj
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h j a w) (one_cut hr hq a)

theorem act_nn (hr : SmallRoot g r) (hp : Normal p) {F : Code → ℝ} (hF : ∀ x, 0 ≤ F x) :
    0 ≤ act (rate g) (den g r) p F := by
  rw [act_sum]
  exact sum_nonneg fun i hi ↦ mul_nonneg (one_cut hr hp (mem_roots.mp hi).1) (hF _)

/-! ### Interaction and pairing -/

theorem retained_nn (g : ℕ) (p q : Code) : 0 ≤ retained (rate g) p q := by
  rw [retained_ker]
  exact ker_nn (rate_nn g) _ _ _ _

theorem interaction_nn (hr : SmallRoot g r) (p q : Code) :
    0 ≤ interaction (rate g) (den g r) p q :=
  add_nonneg (div_nonneg (retained_nn _ _ _) (den_gt hr).le)
    (mul_nonneg (div_nonneg (retained_nn _ _ _) (den_gt hr).le)
      (div_nonneg (retained_nn _ _ _) (den_gt hr).le))

/-- Both terms of the interaction carry the factor of the first code. -/
theorem interaction_scale (hr : SmallRoot g r) {f : ℝ} {a b : Code} (q : Code)
    (x : f * retained (rate g) a q ≤ retained (rate g) b q)
    (y : f * retained (rate g) a [] ≤ retained (rate g) b []) :
    f * interaction (rate g) (den g r) a q ≤ interaction (rate g) (den g r) b q := by
  have d0 := (den_gt hr).le
  have part {s t : ℝ} (h : f*s ≤ t) : f * (s / den g r) ≤ t / den g r := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h d0
  unfold interaction
  rw [mul_add,← mul_assoc]
  exact add_le_add (part x) (mul_le_mul_of_nonneg_right (part y)
    (div_nonneg (retained_nn _ _ _) d0))

theorem factor_take (C : ℝ) (p : Code) {n : ℕ} (h : e+1 ≤ n) :
    factor C (p.take n) e = factor C p e := by
  unfold factor
  rw [width_take p h]

/-- **One interior insertion.** The paired price of the served code
dominates the factor of the inserted gap times the price of the source,
against every whole partner. -/
theorem paired_step (hr : SmallRoot g r) (h : Slot e c p) (e0 : 0 < e) (ec : e ≤ c.length)
    (hc : Whole c) (hp : Whole p) (hq : Whole q) :
    factor (cat r) p e * paired (rate g) (den g r) c q ≤ paired (rate g) (den g r) p q := by
  unfold paired
  refine act_same hr hq.1 _ fun j hj wj ↦ ?_
  have hb : Whole (q.take j) := prefix_whole hq j (Nat.lt_succ_of_le hj) wj
  refine act_step hr h e0 ec hc.1 hp.1 (fun _ ↦ interaction_nn hr _ _)
    (fun _ ↦ interaction_nn hr _ _) (fun i s w ↦ ?_) fun i s a w ↦ ?_
  · have t := h.take (s.le.trans ec)
    rw [skip_lt s] at t
    have u := interaction_scale (f := 1) hr (q.take j)
      ((one_mul _).trans_le (retained_embed hr t e0 (hc.1.take i) (hp.1.take i) hb))
      ((one_mul _).trans_le (retained_embed hr t e0 (hc.1.take i) (hp.1.take i) whole_nil))
    rwa [one_mul] at u
  · have t := h.take a
    rw [skip_ge s] at t
    have len : e ≤ (c.take i).length := by rwa [List.length_take,min_eq_left a]
    rw [← factor_take (cat r) p (Nat.succ_le_succ s)]
    exact interaction_scale hr (q.take j)
      (retained_gain hr (cat_root hr) t e0 len (hc.1.take i) (hp.1.take (i+1)) hb)
      (retained_gain hr (cat_root hr) t e0 len (hc.1.take i) (hp.1.take (i+1)) whole_nil)

/-- The factor `C` never needs the width test. -/
theorem paired_plain (hr : SmallRoot g r) (h : Slot e c p) (e0 : 0 < e) (ec : e ≤ c.length)
    (hc : Whole c) (hp : Whole p) (hq : Whole q) :
    cat r * paired (rate g) (den g r) c q ≤ paired (rate g) (den g r) p q :=
  (mul_le_mul_of_nonneg_right ((cat_root hr).le_factor p e) (act_nn hr hq.1 fun _ ↦
    act_nn hr hc.1 fun _ ↦ interaction_nn hr _ _)).trans (paired_step hr h e0 ec hc hp hq)

/-- The full factor when the next gap has width at least one in the code
being served at this step. Its denominator is positive. -/
theorem paired_full (hr : SmallRoot g r) (h : Slot e c p) (e0 : 0 < e) (ec : e ≤ c.length)
    (hw : 1 ≤ width p (e+1)) (hc : Whole c) (hp : Whole p) (hq : Whole q) :
    0 < 2 - cat r ∧
      1/(2-cat r) * paired (rate g) (den g r) c q ≤ paired (rate g) (den g r) p q := by
  refine ⟨(cat_root hr).gap,?_⟩
  have t := paired_step hr h e0 ec hc hp hq
  rwa [factor,ite_eq_left hw,← one_div] at t

/-! ### Equal length, and the other side -/

/-- No insertion: equal length and no tighter barrier. These are the two
fields of the relation `Wider`. -/
theorem paired_wider (hr : SmallRoot g r) (len : c.length = p.length)
    (le : ∀ j ≤ c.length, width c j ≤ width p j) (hc : Whole c) (hp : Whole p) (hq : Whole q) :
    paired (rate g) (den g r) c q ≤ paired (rate g) (den g r) p q := by
  have s {j : ℕ} (hj : j ≤ c.length) : skip (c.length+1) j = j := skip_lt (Nat.lt_succ_of_le hj)
  have h : Slot (c.length+1) c p := by
    refine ⟨by rw [s le_rfl,len],fun j hj ↦ ?_⟩
    rw [s hj,s ((low_le c j).trans hj)]
    exact Nat.sub_le_sub_left (le j hj) j
  have e0 : 0 < c.length+1 := Nat.succ_pos _
  rw [← one_mul (paired _ _ c q)]
  unfold paired
  refine act_same hr hq.1 _ fun j hj wj ↦ ?_
  have hb : Whole (q.take j) := prefix_whole hq j (Nat.lt_succ_of_le hj) wj
  rw [one_mul,act_sum,act_sum]
  refine inject (skip_strict (c.length+1)).injective (fun i hi ↦ ?_) (fun i hi ↦ ?_)
    fun i hi ↦ mul_nonneg (one_cut hr hp.1 (mem_roots.mp hi).1) (interaction_nn hr _ _)
  · obtain ⟨a,w⟩ := mem_roots.mp hi
    exact mem_roots.mpr ⟨h.within a,h.root e0 hp.1 a w⟩
  obtain ⟨a,w⟩ := mem_roots.mp hi
  have t := h.take a
  rw [s a] at t ⊢
  refine mul_le_mul ?_ ?_ (interaction_nn hr _ _) (one_cut hr hp.1 (a.trans_eq len))
  · rcases Nat.lt_or_ge c.length 1 with z|z
    · have ce : c = [] := List.length_eq_zero_iff.mp (by omega)
      have pe : p = [] := List.length_eq_zero_iff.mp (by omega)
      rw [ce,pe]
    · have u := tour_embed hr h hc.1 hp.1 (max 1 i) (max_le z a)
      rwa [s (max_le z a)] at u
  · have u := interaction_scale (f := 1) hr (q.take j)
      ((one_mul _).trans_le (retained_embed hr t e0 (hc.1.take i) (hp.1.take i) hb))
      ((one_mul _).trans_le (retained_embed hr t e0 (hc.1.take i) (hp.1.take i) whole_nil))
    rwa [one_mul] at u

theorem retained_flip (z : ℝ) (p q : Code) : retained z p q = retained z q p := by
  refine (turn.tsum_eq fun F ↦ z^nodes F * (hit p F.mirror:ℝ) * hit q F).symm.trans
    (tsum_congr fun F ↦ ?_)
  change z^nodes F.mirror * (hit p F.mirror.mirror:ℝ) * hit q F.mirror = _
  rw [nodes_mirror,mirror_mirror]
  ring

theorem paired_flip (z d : ℝ) (p q : Code) : paired z d p q = paired z d q p := by
  have i (a b : Code) : interaction z d a b = interaction z d b a := by
    unfold interaction
    rw [retained_flip z a b,mul_comm (retained z a [] / d)]
  unfold paired
  simp only [act_sum,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  rw [i (p.take x),mul_left_comm]

theorem paired_nn (hr : SmallRoot g r) (hp : Normal p) (hq : Normal q) :
    0 ≤ paired (rate g) (den g r) p q :=
  act_nn hr hq fun _ ↦ act_nn hr hp fun _ ↦ interaction_nn hr _ _

end
end Domino.Checker.Direct.Cuts.GapStep
