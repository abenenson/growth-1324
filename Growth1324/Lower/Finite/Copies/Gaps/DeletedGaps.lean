module

public import Growth1324.Lower.Finite.Jumps.ProfileDomination

/-! # Serving an interval by a code with some gaps deleted

A code `c` may be shorter than the interval `p` it is priced for. The witness
is a strictly increasing map of gaps that fixes gap zero and never tightens a
barrier. At a small root, for whole codes the paired kernel grows from `c` to `p` against any partner
that grows the same way. Equal length is the case of the identity map.

The retained count of the empty code is one on the empty forest, and zero for
every other code. An interaction may therefore compare the empty code with the
empty code only. The prefixes met in a paired action respect this, since gap
zero goes to gap zero.
-/
@[expose] public section
namespace Domino.Checker.Direct.Cuts
open Forest Finset
noncomputable section

/-- Gap `j` of `c` is gap `f j` of `p`. The barrier of a gap is `j - width j`,
the first gap open to the children of a root placed at `j`. -/
structure Embeds (f : ℕ → ℕ) (c p : Code) : Prop where
  strict : StrictMono f
  last : f c.length ≤ p.length
  barrier : ∀ j ≤ c.length, f j - width p (f j) ≤ f (j - width c j)

/-- The based relation. Without `f 0 = 0` the mixed difference can fall. -/
def Lift (c p : Code) : Prop := ∃ f : ℕ → ℕ, f 0 = 0 ∧ Embeds f c p

/-- What the interaction needs. An empty code may only meet an empty code. -/
def Matched (c p : Code) : Prop := (c = [] ∧ p = []) ∨ (c ≠ [] ∧ Lift c p)

/-! ### Sums along an injection of gaps -/

private theorem range_sum (n : ℕ) (A : ℕ → ℝ) :
    ((List.range n).map A).sum = ∑ i ∈ range n, A i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ]; simp

private theorem filter_sum (n : ℕ) (P : ℕ → Bool) (A : ℕ → ℝ) :
    (((List.range n).filter P).map A).sum = ∑ i ∈ (range n).filter (fun i ↦ P i = true), A i := by
  have e (l : List ℕ) :
      ((l.filter P).map A).sum = (l.map fun i ↦ if P i then A i else 0).sum := by
    induction l with
    | nil => rfl
    | cons i l ih => cases e : P i <;> simp [e,ih]
  rw [e,range_sum,sum_filter]

private theorem inject_nat {f : ℕ → ℕ} (hf : StrictMono f) {s t : Finset ℕ} {A B : ℕ → ℕ}
    (st : ∀ i ∈ s, f i ∈ t) (h : ∀ i ∈ s, A i ≤ B (f i)) :
    ∑ i ∈ s, A i ≤ ∑ j ∈ t, B j := by
  have e : ∑ j ∈ s.image f, B j = ∑ i ∈ s, B (f i) :=
    sum_image fun _ _ _ _ h ↦ hf.injective h
  exact (sum_le_sum h).trans (e.ge.trans (sum_le_sum_of_subset (image_subset_iff.mpr st)))

private theorem inject {f : ℕ → ℕ} (hf : Function.Injective f) {s t : Finset ℕ} {A B : ℕ → ℝ}
    (st : ∀ i ∈ s, f i ∈ t) (h : ∀ i ∈ s, A i ≤ B (f i)) (nn : ∀ j ∈ t, 0 ≤ B j) :
    ∑ i ∈ s, A i ≤ ∑ j ∈ t, B j := by
  have e : ∑ j ∈ s.image f, B j = ∑ i ∈ s, B (f i) :=
    sum_image fun _ _ _ _ h ↦ hf h
  exact (sum_le_sum h).trans (e.ge.trans (sum_le_sum_of_subset_of_nonneg
    (image_subset_iff.mpr st) fun j hj _ ↦ nn j hj))

/-- The placements that use gap zero, split at the first root. This is the
local identity inside `Wider.first_le`, stated for one code. -/
private theorem first_split (a : Code) (C F : Forest) (m : ℕ) :
    place a (.node C F) 0 m - place a (.node C F) 1 m =
      place a F 0 m + ∑ j ∈ Ico 1 (m+1),
        (place a C (floorGap a 0 j) j - place a C (floorGap a 1 j) j) * place a F j m := by
  rw [place,place,sum_eq_sum_Ico_succ_bot (by omega)]
  simp only [floorGap,Nat.zero_sub,max_self,(end_zero a C).2,one_mul,Nat.sub_mul]
  rw [Finset.sum_tsub_distrib _ (fun j _ ↦ Nat.mul_le_mul_right _
    (restrict_left a C (max_le_max_right _ (Nat.zero_le 1))))]
  have he := Finset.sum_le_sum (s := Ico 1 (m+1)) fun j _ ↦ Nat.mul_le_mul_right
    (place a F j m) (restrict_left a C (k := j)
      (max_le_max_right (j-width a j) (Nat.zero_le 1)))
  exact (Nat.add_sub_assoc he _)

/-- A whole code never has a width beyond its gap. -/
theorem width_le {p : Code} (hp : Whole p) {j : ℕ} (hj : j ≤ p.length) : width p j ≤ j := by
  have h := width_part p 0 p.length j (by omega)
  rw [hp.1.full,Nat.zero_add] at h
  omega

theorem one_le_paths {g : ℕ} {r : ℝ} (hr : SmallRoot g r) (k : ℕ) (p : Code) :
    1 ≤ paths (rate g) (den g r) k p := by
  cases k with
  | zero => exact le_rfl
  | succ k =>
    rw [paths,range_sum]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ mul_nonneg
      (div_nonneg (Wider.edge_nn _ _) (Wider.den_nn hr)) (Wider.paths_nn hr _ _))

namespace Embeds
variable {f : ℕ → ℕ} {c p : Code} {g : ℕ} {r : ℝ}

theorem within (h : Embeds f c p) {j : ℕ} (hj : j ≤ c.length) : f j ≤ p.length :=
  (h.strict.monotone hj).trans h.last

theorem pos (h : Embeds f c p) {j : ℕ} (hj : 0 < j) : 0 < f j :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) (h.strict hj)

theorem le_map (h : Embeds f c p) (j : ℕ) : j ≤ f j := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih => exact Nat.succ_le_of_lt (ih.trans_lt (h.strict (Nat.lt_succ_self j)))

theorem mem (h : Embeds f c p) {i i' j j' k : ℕ} (hi : i' ≤ f i) (le : f j ≤ j')
    (hk : k ∈ Ico i (j+1)) : f k ∈ Ico i' (j'+1) := by
  obtain ⟨a,b⟩ := mem_Ico.mp hk
  exact mem_Ico.mpr ⟨hi.trans (h.strict.monotone a),
    Nat.lt_succ_of_le ((h.strict.monotone (Nat.le_of_lt_succ b)).trans le)⟩

theorem floor_le (h : Embeds f c p) {i i' k : ℕ} (hi : i' ≤ f i) (hk : k ≤ c.length) :
    floorGap p i' (f k) ≤ f (floorGap c i k) := by
  unfold floorGap
  exact max_le (hi.trans (h.strict.monotone (le_max_left _ _)))
    ((h.barrier k hk).trans (h.strict.monotone (le_max_right _ _)))

/-- Every placement in `c` moves to a different placement in `p`. -/
theorem place_le (h : Embeds f c p) (F : Forest) {i i' j j' : ℕ}
    (hi : i' ≤ f i) (hj : j ≤ c.length) (le : f j ≤ j') :
    place c F i j ≤ place p F i' j' := by
  induction F generalizing i i' j j' with
  | nil => exact le_rfl
  | node C F hC hF =>
    rw [place,place]
    refine inject_nat h.strict (fun k hk ↦ h.mem hi le hk) fun k hk ↦ ?_
    have kc : k ≤ c.length := (Nat.le_of_lt_succ (mem_Ico.mp hk).2).trans hj
    exact Nat.mul_le_mul (hC (h.floor_le hi kc) kc le_rfl) (hF le_rfl hj le)

/-- The same for placements that use gap zero. This is where `f 0 = 0` enters. -/
theorem first_le (h : Embeds f c p) (h0 : f 0 = 0) (F : Forest) {j j' : ℕ}
    (hj : j ≤ c.length) (le : f j ≤ j') :
    place c F 0 j - place c F 1 j ≤ place p F 0 j' - place p F 1 j' := by
  induction F generalizing j j' with
  | nil => exact le_rfl
  | node C F hC _ =>
    rw [first_split,first_split]
    refine Nat.add_le_add (h.place_le F (Nat.zero_le _) hj le) ?_
    refine inject_nat h.strict (fun k hk ↦ h.mem (h.pos Nat.zero_lt_one) le hk) fun k hk ↦ ?_
    have kc : k ≤ c.length := (Nat.le_of_lt_succ (mem_Ico.mp hk).2).trans hj
    refine Nat.mul_le_mul ?_ (h.place_le F le_rfl hj le)
    by_cases e : k ≤ width c k
    · have b : f k - width p (f k) = 0 := by
        have b := h.barrier k kc
        rw [Nat.sub_eq_zero_of_le e,h0] at b
        omega
      simp only [floorGap,Nat.sub_eq_zero_of_le e,b,max_eq_left (Nat.zero_le _)]
      exact hC kc le_rfl
    · have eq : floorGap c 0 k = floorGap c 1 k := by unfold floorGap; omega
      simp [eq]

/-- False for `c = []` and `p ≠ []`: the empty forest has `hit [] .nil = 1`
and `hit p .nil = 0`. -/
theorem hit_le (h : Embeds f c p) (h0 : f 0 = 0) (ne : c ≠ []) (F : Forest) :
    hit c F ≤ hit p F := by
  have hc := List.length_pos_iff.mpr ne
  have hp : 0 < p.length := (h.pos hc).trans_le h.last
  have np := List.length_pos_iff.mp hp
  simp only [hit,omitted,List.isEmpty_iff,ite_eq_right ne,ite_eq_right np,tail]
  rw [all_part _ _ hc le_rfl,all_part _ _ hp le_rfl,allAt,allAt]
  exact h.first_le h0 F le_rfl h.last

theorem single (hr : SmallRoot g r) (h : Embeds f c p) {j : ℕ} (hj : j ≤ c.length) :
    joint (rate g) (part c (j-width c j) j) [] ≤
      joint (rate g) (part p (f j-width p (f j)) (f j)) [] := by
  have hn : 0 ≤ rate g := by unfold rate; positivity
  unfold joint
  refine (joint_sum hr (normal_part _ _ _) whole_nil).summable.tsum_le_tsum
    (fun F ↦ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr ?_) (pow_nonneg hn _)) (Nat.cast_nonneg _))
    (joint_sum hr (normal_part _ _ _) whole_nil).summable
  rw [all_part _ _ (Nat.sub_le ..) hj,all_part _ _ (Nat.sub_le ..) (h.within hj)]
  exact h.place_le _ (h.barrier j hj) hj le_rfl

/-- A suffix embeds in any suffix that starts no later. Gap zero need not be
fixed, and the path weights do not need it. -/
theorem slice (h : Embeds f c p) {a a' : ℕ} (ha : a ≤ c.length) (le : a' ≤ f a) :
    Embeds (fun k ↦ f (a+k) - a') (part c a c.length) (part p a' p.length) := by
  have low (k : ℕ) : a' ≤ f (a+k) := le.trans (h.strict.monotone (Nat.le_add_right _ _))
  have l1 : (part c a c.length).length = c.length-a := by rw [length_part,min_self]
  have l2 : (part p a' p.length).length = p.length-a' := by rw [length_part,min_self]
  refine ⟨?_,?_,?_⟩
  · intro x y xy
    have s := h.strict (Nat.add_lt_add_left xy a)
    have lx := low x
    change f (a+x) - a' < f (a+y) - a'
    omega
  · rw [l1,l2,Nat.add_sub_of_le ha]
    exact Nat.sub_le_sub_right h.last _
  · intro k hk
    rw [l1] at hk
    have kc : a+k ≤ c.length := by omega
    have top := h.within kc
    have b := h.barrier (a+k) kc
    have m := h.strict.monotone
      (show a+k-width c (a+k) ≤ a+(k-min (width c (a+k)) k) by omega)
    have lk := low k
    change f (a+k) - a' - width (part p a' p.length) (f (a+k) - a') ≤
      f (a+(k-width (part c a c.length) k)) - a'
    rw [width_part p a' p.length (f (a+k)-a') (by omega),width_part c a c.length k hk,
      Nat.add_sub_of_le lk]
    omega

theorem paths_le (hr : SmallRoot g r) {k k' : ℕ} (kk : k ≤ k') (h : Embeds f c p) :
    paths (rate g) (den g r) k c ≤ paths (rate g) (den g r) k' p := by
  induction k generalizing k' c p f with
  | zero => exact one_le_paths hr k' p
  | succ k ih =>
    cases k' with
    | zero => omega
    | succ k' =>
      have back (i : ℕ) : f (i+1) - 1 + 1 = f (i+1) := Nat.sub_add_cancel (h.pos (Nat.succ_pos i))
      rw [paths,paths,range_sum,range_sum]
      refine add_le_add le_rfl (inject (f := fun i ↦ f (i+1) - 1) ?_ ?_ ?_ ?_)
      · intro x y (e : f (x+1) - 1 = f (y+1) - 1)
        have hx := back x
        have hy := back y
        exact Nat.add_right_cancel (h.strict.injective (show f (x+1) = f (y+1) by omega))
      · intro i hi
        have top := h.within (Nat.succ_le_of_lt (mem_range.mp hi))
        have hx := back i
        change f (i+1) ≤ p.length at top
        refine mem_range.mpr ?_
        omega
      · intro i hi
        have hi' : i+1 ≤ c.length := mem_range.mp hi
        simp only [back]
        exact mul_le_mul (div_le_div_of_nonneg_right (h.single hr hi') (Wider.den_nn hr))
          (ih (Nat.le_of_succ_le_succ kk) (h.slice hi' le_rfl)) (Wider.paths_nn hr _ _)
          (div_nonneg (Wider.edge_nn _ _) (Wider.den_nn hr))
      · exact fun _ _ ↦ mul_nonneg
          (div_nonneg (Wider.edge_nn _ _) (Wider.den_nn hr)) (Wider.paths_nn hr _ _)

theorem suffix_le (hr : SmallRoot g r) (h : Embeds f c p) {i : ℕ} (hi : i ≤ c.length) :
    paths (rate g) (den g r) c.length (part c (max 1 i) c.length) ≤
      paths (rate g) (den g r) p.length (part p (max 1 (f i)) p.length) := by
  rcases Nat.eq_zero_or_pos c.length with z|nz
  · rw [z,paths]
    exact one_le_paths hr _ _
  have one : 0 < max 1 i := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 i)
  exact (h.slice (max_le nz hi)
    (max_le (h.pos one) (h.strict.monotone (le_max_right 1 i)))).paths_le hr
      ((h.le_map _).trans h.last)

/-- Complete root boundaries go to complete root boundaries. So `c` never has
more roots than `p`. -/
theorem root (h : Embeds f c p) (h0 : f 0 = 0) (hp : Whole p) {j : ℕ} (hj : j ≤ c.length)
    (e : width c j = j) : width p (f j) = f j := by
  have b := h.barrier j hj
  rw [e,Nat.sub_self,h0] at b
  have w := width_le hp (h.within hj)
  omega

theorem take (h : Embeds f c p) (h0 : f 0 = 0) {i : ℕ} (hi : i ≤ c.length) :
    Matched (c.take i) (p.take (f i)) := by
  rcases Nat.eq_zero_or_pos i with rfl|pos
  · exact .inl ⟨by simp,by simp [h0]⟩
  have l1 : (c.take i).length = i := by rw [List.length_take,min_eq_left hi]
  have l2 : (p.take (f i)).length = f i := by rw [List.length_take,min_eq_left (h.within hi)]
  have w (a : Code) {n j : ℕ} (hj : j ≤ n) : width (a.take n) j = width a j := by
    cases j with
    | zero => rfl
    | succ j => simp [width,List.getElem?_take_of_lt (show j < n from hj)]
  refine .inr ⟨List.length_pos_iff.mp (pos.trans_eq l1.symm),f,h0,h.strict,
    (congrArg f l1).le.trans l2.ge,?_⟩
  intro j hj
  rw [l1] at hj
  rw [w p (h.strict.monotone hj),w c hj]
  exact h.barrier j (hj.trans hi)

theorem act_le (hr : SmallRoot g r) (h : Embeds f c p) (h0 : f 0 = 0) (hp : Whole p)
    {A B : Code → ℝ} (ha : ∀ x, 0 ≤ A x) (hb : ∀ x, 0 ≤ B x)
    (ab : ∀ i ≤ c.length, width c i = i → A (c.take i) ≤ B (p.take (f i))) :
    act (rate g) (den g r) c A ≤ act (rate g) (den g r) p B := by
  unfold act
  rw [filter_sum,filter_sum]
  refine inject h.strict.injective ?_ ?_
    (fun _ _ ↦ mul_nonneg (Wider.paths_nn hr _ _) (hb _))
  · intro i hi
    obtain ⟨m,e⟩ := mem_filter.mp hi
    have ic : i ≤ c.length := Nat.le_of_lt_succ (mem_range.mp m)
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (h.within ic)),
      beq_iff_eq.mpr (h.root h0 hp ic (eq_of_beq e))⟩
  · intro i hi
    obtain ⟨m,e⟩ := mem_filter.mp hi
    have ic : i ≤ c.length := Nat.le_of_lt_succ (mem_range.mp m)
    exact mul_le_mul (h.suffix_le hr ic) (ab i ic (eq_of_beq e)) (ha _) (Wider.paths_nn hr _ _)

end Embeds

namespace Matched
variable {c p u v : Code} {g : ℕ} {r : ℝ}

theorem empty : Matched [] [] := .inl ⟨rfl,rfl⟩

theorem hit_le (h : Matched c p) (F : Forest) : hit c F ≤ hit p F := by
  rcases h with ⟨rfl,rfl⟩|⟨ne,f,h0,h⟩
  · exact le_rfl
  · exact h.hit_le h0 ne F

theorem retained_le (hr : SmallRoot g r) (h : Matched c p) (k : Matched u v)
    (hc : Whole c) (hp : Whole p) (hu : Whole u) (hv : Whole v) :
    retained (rate g) c u ≤ retained (rate g) p v := by
  unfold retained
  have hn : 0 ≤ rate g := by unfold rate; positivity
  exact (retained_sum hr hc hu).summable.tsum_le_tsum (fun F ↦
    mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h.hit_le _)) (pow_nonneg hn _))
      (Nat.cast_le.mpr (k.hit_le _)) (Nat.cast_nonneg _)
      (mul_nonneg (pow_nonneg hn _) (Nat.cast_nonneg _))) (retained_sum hr hp hv).summable

theorem interaction_le (hr : SmallRoot g r) (h : Matched c p) (k : Matched u v)
    (hc : Whole c) (hp : Whole p) (hu : Whole u) (hv : Whole v) :
    interaction (rate g) (den g r) c u ≤ interaction (rate g) (den g r) p v := by
  unfold interaction
  have hd := Wider.den_nn hr
  exact add_le_add (div_le_div_of_nonneg_right (h.retained_le hr k hc hp hu hv) hd)
    (mul_le_mul
      (div_le_div_of_nonneg_right (h.retained_le hr empty hc hp whole_nil whole_nil) hd)
      (div_le_div_of_nonneg_right (k.retained_le hr empty hu hv whole_nil whole_nil) hd)
      (div_nonneg (Wider.retain_nn _ _ _) hd) (div_nonneg (Wider.retain_nn _ _ _) hd))

end Matched

namespace Lift
variable {c p q u v : Code} {g : ℕ} {r : ℝ}

/-- `Wider c p` gives a lift via the identity map. -/
theorem of_wider (h : Wider c p) : Lift c p :=
  ⟨id,rfl,strictMono_id,h.len.le,fun j hj ↦ Nat.sub_le_sub_left (h.le j hj) j⟩

theorem refl (p : Code) : Lift p p := of_wider (Wider.refl p)

/-- The empty code lifts to every code. -/
theorem of_nil (p : Code) : Lift [] p := by
  refine ⟨id,rfl,strictMono_id,Nat.zero_le _,fun j hj ↦ ?_⟩
  have e : j = 0 := Nat.eq_zero_of_le_zero hj
  subst e
  exact Nat.sub_le_sub_left (Nat.zero_le _) 0

theorem trans (h : Lift c p) (k : Lift p q) : Lift c q := by
  obtain ⟨f,f0,hf⟩ := h
  obtain ⟨e,e0,he⟩ := k
  exact ⟨e ∘ f,(congrArg e f0).trans e0,he.strict.comp hf.strict,
    (he.strict.monotone hf.last).trans he.last,
    fun j hj ↦ (he.barrier _ (hf.within hj)).trans (he.strict.monotone (hf.barrier j hj))⟩

/-- Only an empty code can serve an empty interval. -/
theorem nil_right (h : Lift c []) : c = [] := by
  obtain ⟨f,_,hf⟩ := h
  exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero ((hf.le_map _).trans hf.last))

/-- **Gap deletion.** At a small root, lifts between whole codes on both sides can only increase the paired kernel. The
empty code is allowed here, because only its cut zero is used. -/
theorem paired_le (hr : SmallRoot g r) (h : Lift c p) (k : Lift u v)
    (hc : Whole c) (hp : Whole p) (hu : Whole u) (hv : Whole v) :
    paired (rate g) (den g r) c u ≤ paired (rate g) (den g r) p v := by
  obtain ⟨f,f0,hf⟩ := h
  obtain ⟨e,e0,he⟩ := k
  unfold paired
  refine he.act_le hr e0 hv (fun _ ↦ Wider.act_nn hr _ fun _ ↦ Wider.interaction_nn hr _ _)
    (fun _ ↦ Wider.act_nn hr _ fun _ ↦ Wider.interaction_nn hr _ _) ?_
  intro j hj wj
  refine hf.act_le hr f0 hp (fun _ ↦ Wider.interaction_nn hr _ _)
    (fun _ ↦ Wider.interaction_nn hr _ _) ?_
  intro i hi wi
  exact Matched.interaction_le hr (hf.take f0 hi) (he.take e0 hj)
    (prefix_whole hc i (Nat.lt_succ_of_le hi) wi)
    (prefix_whole hp (f i) (Nat.lt_succ_of_le (hf.within hi)) (hf.root f0 hp hi wi))
    (prefix_whole hu j (Nat.lt_succ_of_le hj) wj)
    (prefix_whole hv (e j) (Nat.lt_succ_of_le (he.within hj)) (he.root e0 hv hj wj))

end Lift

/-! ### A finite witness -/

/-- `k j` is the retained gap of `p` behind gap `j` of `c`. Only the values up
to `c.length` matter. -/
def Kept (k : ℕ → ℕ) (c p : Code) : Prop :=
  k 0 = 0 ∧ k c.length ≤ p.length ∧ (∀ j < c.length, k j < k (j+1)) ∧
    ∀ j ≤ c.length, k j - width p (k j) ≤ k (j - width c j)

instance (k : ℕ → ℕ) (c p : Code) : Decidable (Kept k c p) :=
  inferInstanceAs (Decidable (k 0 = 0 ∧ k c.length ≤ p.length ∧
    (∀ j < c.length, k j < k (j+1)) ∧
    ∀ j ≤ c.length, k j - width p (k j) ≤ k (j - width c j)))

def stretch (n : ℕ) (k : ℕ → ℕ) (j : ℕ) : ℕ := if j ≤ n then k j else k n + (j-n)

theorem stretch_strict {n : ℕ} {k : ℕ → ℕ} (h : ∀ j < n, k j < k (j+1)) :
    StrictMono (stretch n k) := by
  apply strictMono_nat_of_lt_succ
  intro j
  unfold stretch
  rcases Nat.lt_trichotomy j n with lt|eq|gt
  · rw [ite_eq_left (show j ≤ n by omega),ite_eq_left (show j+1 ≤ n by omega)]
    exact h j lt
  · rw [ite_eq_left (show j ≤ n by omega),ite_eq_right (show ¬ j+1 ≤ n by omega),eq]
    omega
  · rw [ite_eq_right (show ¬ j ≤ n by omega),ite_eq_right (show ¬ j+1 ≤ n by omega)]
    omega

theorem Kept.lift {k : ℕ → ℕ} {c p : Code} (h : Kept k c p) : Lift c p := by
  obtain ⟨h0,hl,hs,hb⟩ := h
  have inside {j : ℕ} (hj : j ≤ c.length) : stretch c.length k j = k j := ite_eq_left hj
  refine ⟨stretch c.length k,(inside (Nat.zero_le _)).trans h0,stretch_strict hs,?_,?_⟩
  · rw [inside le_rfl]
    exact hl
  · intro j hj
    rw [inside hj,inside ((Nat.sub_le _ _).trans hj)]
    exact hb j hj

end
end Domino.Checker.Direct.Cuts
