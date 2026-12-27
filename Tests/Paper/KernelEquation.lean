import Tests.Paper.VectorEquations
import Tests.Paper.SecondEquation

/-! # Section 5.2, the equation (42), (eq:kernel)

The equation holds for 0 < s < 1 and 0 < t < 1/10, on the curve t = θ(y) with 0 < s ≤ y < y₀, and at
the end t = τ of the curve with 0 < s ≤ y₀. It is (50), (eq:red), for 𝐗 = 1, where W comes from the
equations that define 𝒦. -/
namespace PaperLower
open Domino Domino.Motif Domino.Checker.Direct.Cuts
open Set
noncomputable section

/-! ### No divisor of 𝒦 is zero -/

/-- For 0 ≤ s ≤ y ≤ y₀ with y > 0 the point (s,θ(y),𝓕(s,θ(y))) lies in the region of the turn test. -/
private theorem value_region {s y : ℝ} (hy : y ∈ Ioc 0 y₀) (hs : 0 ≤ s) (le : s ≤ y) :
    (s,θ y,𝓕 s (θ y)) ∈ Eight.Station.rect := by
  have pos := (θ_pos hy).le
  have h := curve_series hy
  rw [hasSum_pairs,storedTerm_marker] at h
  have r (p : Pair) := Eight.term_range p hs le pos (le_refl (θ y))
  have sum : Summable (fun p : Pair ↦ Eight.term p s (θ y)) :=
    Summable.of_nonneg_of_le (fun p ↦ (r p).1) (fun p ↦ (r p).2) h.summable
  have q (p : Pair) := Eight.term_range p hs (le_refl s) (le_refl 0) pos
  have start : Summable (fun p : Pair ↦ Eight.term p s 0) :=
    Summable.of_nonneg_of_le (fun p ↦ (q p).1) (fun p ↦ (q p).2) sum
  have low : 1 ≤ 𝓕 s (θ y) := by
    rw [𝓕_eq,← Eight.local_zero s]
    exact hasSum_le (fun p ↦ (q p).2) start.hasSum sum.hasSum
  have high : 𝓕 s (θ y) ≤ Y y := by
    rw [𝓕_eq]
    exact hasSum_le (fun p ↦ (r p).2) sum.hasSum h
  have c := curve_region (Ioc_subset_Icc_self hy)
  exact ⟨⟨hs,pos,low⟩,le.trans c.2.1,c.2.2.1,high.trans c.2.2.2⟩

section
variable {s t : ℝ}

/-- The divisors in the elimination that defines 𝒦(s,t,a) are not zero at a = 𝓕(s,t). -/
theorem divisors_ne (h : Used s t ∨ AtEnd s t) : Eight.safeAt s t (𝓕 s t) := by
  rcases h with (⟨hs,ht⟩|⟨y,hy,pos,le,rfl⟩)|⟨pos,le,rfl⟩
  · rw [𝓕_eq]
    exact value_safe hs ht
  · exact Eight.Station.safe_rect.safe (value_region ⟨pos.trans_le le,hy.le⟩ pos.le le)
  · exact Eight.Station.safe_rect.safe (value_region (right_mem_Ioc.mpr y₀_pos) pos.le le)

/-! ### The vectors solve the equations that define 𝒦 -/

private theorem used_coordinates (h : Used s t) :
    (vecA s t (fun _ ↦ 1)).empty = Eight.u t ∧
    (vecA s t (fun _ ↦ 1)).single =
      (vecW s t (fun _ ↦ 1)).single + t * (vecA s t (fun _ ↦ 1)).empty ∧
    (vecA s t (fun _ ↦ 1)).l = (vecW s t (fun _ ↦ 1)).l + t * (vecA s t (fun _ ↦ 1)).val ∧
    (vecA s t (fun _ ↦ 1)).tree =
      (vecW s t (fun _ ↦ 1)).tree + 0.7651 * t * (vecA s t (fun _ ↦ 1)).l ∧
    (vecA s t (fun _ ↦ 1)).ll = (vecW s t (fun _ ↦ 1)).ll + t * (vecA s t (fun _ ↦ 1)).l := by
  obtain ⟨T,V,w,x,reg,hx,pos,le,_,e,hi⟩ := used_regular h
  have r := reg.red Eight.weight_one hx pos le
  have z := reg.empty_value hx (e.trans_lt hi).le s
  rw [e,← used_vecA h Eight.weight_one] at z
  rw [e,← used_vecA h Eight.weight_one,← used_vecW h Eight.weight_one] at r
  have y : Eight.chosen.y = 0.7651 := by norm_num [Eight.Weights.y,Eight.chosen]
  refine ⟨z,?_,r.last,?_,r.two⟩
  · rw [r.single,r.empty]
  · rw [r.tree,y]
    ring

/-- The vectors A, W and W^ϖ of convergent sums solve the equations that define 𝒦(s,t,a) for
a = 𝓕(s,t). In particular A has the coordinate A_∅(1) at 𝟏_{U=∅}. -/
theorem series_system (h : Used s t ∨ AtEnd s t) :
    KernelSystem s t (𝓕 s t) (vecA s t (fun _ ↦ 1)) (vecW s t (fun _ ↦ 1)) (vecW s t ϖstar) := by
  have b := (eq_blue h).2
  have c := (eq_child h).2
  rcases h with h|⟨pos,le,rfl⟩
  · obtain ⟨e,f,g,i,j⟩ := used_coordinates h
    exact ⟨e,rfl,f,g,i,j,b,c⟩
  have p : ContinuousWithinAt (fun y ↦ Eight.pack (vecA (min s y) (θ y) (fun _ ↦ 1)))
      (Iio y₀) y₀ := left_vecA pos one_bounded
  have q : ContinuousWithinAt (fun y ↦ Eight.pack (vecW (min s y) (θ y) (fun _ ↦ 1)))
      (Iio y₀) y₀ := left_vecW pos one_bounded
  have t₀ : ContinuousWithinAt θ (Iio y₀) y₀ := turn.flat.continuousWithinAt
  have u₀ : ContinuousWithinAt (fun y ↦ Eight.u (θ y)) (Iio y₀) y₀ :=
    (Eight.u_smooth contDiffAt_id turn.size_pos.le turn.upper).continuousAt.comp_continuousWithinAt
      (f := θ) t₀
  exact {
    known := end_number (fun s t ↦ (vecA s t (fun _ ↦ 1)).empty) (fun _ t ↦ Eight.u t) pos le
      p.fst.fst u₀ fun _ _ u ↦ (used_coordinates u).1
    value := rfl
    single := end_number (fun s t ↦ (vecA s t (fun _ ↦ 1)).single)
      (fun s t ↦ (vecW s t (fun _ ↦ 1)).single + t * (vecA s t (fun _ ↦ 1)).empty) pos le
      p.fst.snd.fst (q.fst.snd.fst.add (t₀.mul p.fst.fst)) fun _ _ u ↦ (used_coordinates u).2.1
    first := end_number (fun s t ↦ (vecA s t (fun _ ↦ 1)).l)
      (fun s t ↦ (vecW s t (fun _ ↦ 1)).l + t * (vecA s t (fun _ ↦ 1)).val) pos le
      p.snd.fst (q.snd.fst.add (t₀.mul p.fst.snd.snd)) fun _ _ u ↦ (used_coordinates u).2.2.1
    second := end_number (fun s t ↦ (vecA s t (fun _ ↦ 1)).tree)
      (fun s t ↦ (vecW s t (fun _ ↦ 1)).tree + 0.7651 * t * (vecA s t (fun _ ↦ 1)).l) pos le
      p.snd.snd.fst (q.snd.snd.fst.add ((continuousWithinAt_const.mul t₀).mul p.snd.fst))
      fun _ _ u ↦ (used_coordinates u).2.2.2.1
    third := end_number (fun s t ↦ (vecA s t (fun _ ↦ 1)).ll)
      (fun s t ↦ (vecW s t (fun _ ↦ 1)).ll + t * (vecA s t (fun _ ↦ 1)).l) pos le
      p.snd.snd.snd (q.snd.snd.snd.add (t₀.mul p.snd.fst))
      fun _ _ u ↦ (used_coordinates u).2.2.2.2
    blue := b
    child := c }

/-- (42), (eq:kernel), 𝒦(s,t,a) + 𝗄_s (a - A(1)) = 0 for a = A(m_s) = 𝓕(s,t). Both series converge,
and no divisor in 𝒦(s,t,a) is zero. -/
theorem eq_kernel (h : Used s t ∨ AtEnd s t) :
    Summable (pairTerm t (fun _ ↦ 1) (mₛ s)) ∧
    Summable (pairTerm t (fun _ ↦ 1) (fun _ ↦ 1)) ∧
    Eight.safeAt s t (𝓕 s t) ∧
    𝒦 s t (𝓕 s t) + kₛ s t * (𝓕 s t - A t (fun _ ↦ 1) (fun _ ↦ 1)) = 0 := by
  have mem : mₛ s ∈ observables s := by simp [observables]
  obtain ⟨a,b,r⟩ := eq_red (X := fun _ ↦ 1)
    (h.imp (fun u ↦ ⟨u,one_bounded.grows⟩) fun u ↦ ⟨u,one_bounded⟩)
  have k := kernel_system (divisors_ne h) (series_system h)
  refine ⟨(a (mₛ s) mem).1.of_abs,b.of_abs,divisors_ne h,?_⟩
  have e : A t (fun _ ↦ 1) (mₛ s) = 𝓕 s t := rfl
  rw [e] at r
  linear_combination k - r

end

/-- info: 'PaperLower.series_system' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms series_system
/-- info: 'PaperLower.eq_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_kernel

end
end PaperLower
