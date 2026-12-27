import Tests.Paper.Convergence
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Appendix D, the points (s,t) at which the equations are used

The equations of Appendix D hold for 0 < s < 1 and 0 < t < 1/10, on the curve t = θ(y) for
0 < s ≤ y < y₀, and at the end of the curve, t = τ and 0 < s ≤ y₀. The first two cases are `Used`,
the third one is `AtEnd`. At the end the functions 𝐗 are bounded by a constant times 1 + k(T).

An equation at the end follows from the equations on the curve. For 0 < s ≤ y₀ take the points
(min(s,y),θ(y)) and let y increase to y₀. All vectors A_𝐗 and W_𝐗 converge, by dominated
convergence. -/
namespace PaperLower
open Domino Domino.Motif Domino.Checker.Direct.Cuts
open Domino.Motif.Eight (Six Regular LinearWeight LeftSix localValue pureSix oneSix leafSix twigSix
  twoSix)
open Filter Topology Set
noncomputable section

/-- The points with 0 < s < 1 and 0 < t < 1/10, and those of the curve with 0 < s ≤ y < y₀. -/
def Used (s t : ℝ) : Prop :=
  (s ∈ Ioo 0 1 ∧ t ∈ Ioo 0 (1/10)) ∨ ∃ y, y < y₀ ∧ 0 < s ∧ s ≤ y ∧ t = θ y

/-- The end of the curve, t = τ and 0 < s ≤ y₀. -/
def AtEnd (s t : ℝ) : Prop := 0 < s ∧ s ≤ y₀ ∧ t = τ

/-- The point (min(s,y),θ(y)) belongs to the curve. -/
theorem used_curve {s y : ℝ} (hs : 0 < s) (hy : y ∈ Ioo 0 y₀) : Used (min s y) (θ y) :=
  .inr ⟨y,hy.2,lt_min hs hy.1,min_le_right _ _,rfl⟩

/-! ### Each point lies on a regular curve -/

/-- A straight line through a point (x₀,t) with s < x₀ < 1. -/
private theorem regular_line {s t : ℝ} (hs : s ∈ Ioo 0 1) (ht : t ∈ Ioo 0 (1/10)) :
    ∃ (T V : ℝ → ℝ) (x₀ : ℝ), Regular T V 1 ∧ x₀ ∈ Ioo 0 1 ∧ s < x₀ ∧ T x₀ = t := by
  obtain ⟨x₀,lo,hi⟩ := exists_between (max_lt hs.2 (by linarith [ht.2] : 10*t < 1))
  obtain ⟨l₁,l₂⟩ := max_lt_iff.mp lo
  have pos : 0 < x₀ := hs.1.trans l₁
  have c : 0 < t/x₀ := div_pos ht.1 pos
  have c' : t/x₀ ≤ 1/10 := by
    rw [div_le_iff₀ pos]
    linarith
  refine ⟨fun x ↦ t/x₀ * x,fun x ↦ localValue x (t/x₀ * x),x₀,?_,⟨pos,hi⟩,l₁,
    div_mul_cancel₀ t pos.ne'⟩
  refine Regular.of_local (continuous_const.mul continuous_id).continuousAt (mul_zero _) ?_
    (Eventually.of_forall fun _ ↦ rfl)
  intro x hx
  refine ⟨analyticAt_const.mul analyticAt_id,?_,mul_pos c hx.1,?_⟩
  · have a := Eight.analytic_weighted_sum (F := fun p y ↦ Eight.term p y (t/x₀ * y))
      (g := fun _ ↦ 1)
      (Eight.term_positive Eight.Power.identity
        ((Eight.Power.const c.le).mul Eight.Power.identity))
      (show (1:ℝ) < 2 by norm_num)
      (by
        simpa only [abs_one,one_mul,mul_one] using
          Eight.origin_sum (s := 1) (t := t/x₀) (by norm_num) (by rwa [abs_of_pos c]))
      ((abs_of_pos hx.1).trans_lt hx.2)
    simpa only [one_mul,localValue] using a
  · have d := ((hasDerivAt_id' x).const_mul (t/x₀)).deriv
    rw [mul_one] at d
    exact c.trans_eq d.symm

/-- The equations of the library are stated along a regular curve T. Each point (s,t) that is used
has t = T(x) for such a curve and a number x ≥ s. -/
theorem used_regular {s t : ℝ} (h : Used s t) :
    ∃ (T V : ℝ → ℝ) (w x : ℝ), Regular T V w ∧ x ∈ Ioo 0 w ∧ 0 < s ∧ s ≤ x ∧ s ≤ 1 ∧
      T x = t ∧ t < 1/5 := by
  rcases h with ⟨hs,ht⟩|⟨y,hy,pos,le,e⟩
  · obtain ⟨T,V,x₀,reg,hx,lt,e⟩ := regular_line hs ht
    exact ⟨T,V,1,x₀,reg,hx,hs.1,lt.le,hs.2.le,e,by linarith [ht.2]⟩
  · have hy' : y ∈ Ioo 0 y₀ := ⟨pos.trans_le le,hy⟩
    exact ⟨θ,Y,y₀,y,turn.regular,hy',pos,le,le.trans (curve_one hy'),e.symm,
      e.trans_lt (curve_fifth hy')⟩

/-! ### The bounds for 𝐗 -/

theorem roots_le (T : Forest) : (rootForests T).length ≤ nodes T := by
  induction T with
  | nil => exact Nat.zero_le _
  | node H G _ ih =>
    rw [rootForests,List.length_cons,show nodes (.node H G) = nodes H + nodes G + 1 from rfl]
    omega

theorem RootBounded.grows {X : Forest → ℝ} (h : RootBounded X) : Grows X := by
  obtain ⟨C,hX⟩ := h
  have hC : 0 ≤ C := by simpa [rootForests] using (abs_nonneg _).trans (hX .nil)
  refine ⟨C,fun T ↦ (hX T).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
  have : ((rootForests T).length : ℝ) ≤ nodes T := Nat.cast_le.mpr (roots_le T)
  linarith

theorem Grows.linear {X : Forest → ℝ} (h : Grows X) : LinearWeight X := by
  obtain ⟨C,hX⟩ := h
  have hC : 0 ≤ C := by simpa [nodes] using (abs_nonneg _).trans (hX .nil)
  refine ⟨C,hC,fun p ↦ (hX p.1).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
  have : (nodes p.1 : ℝ) ≤ Motif.size p := Nat.cast_le.mpr (Nat.le_add_right _ _)
  linarith

theorem one_bounded : RootBounded (fun _ ↦ 1) := by
  refine ⟨1,fun T ↦ ?_⟩
  change |(1:ℝ)| ≤ 1 * (1 + ((rootForests T).length : ℝ))
  rw [abs_one,one_mul]
  exact le_add_of_nonneg_right (Nat.cast_nonneg _)

theorem one_le_marker {s : ℝ} (hs : 0 ≤ s) (U : Forest) : |(1:ℝ)| ≤ Eight.chosen.marker s U := by
  rw [abs_one]
  exact (Eight.marker_mono hs le_rfl U).1

/-! ### The sums and the vectors at the points (s,t) that are used -/

theorem pairTerm_weighed (t : ℝ) (X M : Forest → ℝ) :
    pairTerm t X M = Eight.weighed Eight.allCount X M t := by
  funext p
  simp only [pairTerm,Eight.weighed,Eight.raw,ω,B₂_eq,σ_eq,Motif.size]
  ring

theorem lastTerm_weighed (t : ℝ) (X M : Forest → ℝ) :
    lastTerm t X M = Eight.weighed Eight.blueCount X M t := by
  funext p
  simp only [lastTerm,Eight.weighed,Eight.raw,Bₜ,σ_eq,Motif.size]
  ring

section
variable {s t : ℝ} {X M : Forest → ℝ}

theorem used_sum_A (h : Used s t) (hX : LinearWeight X)
    (hM : ∀ U, |M U| ≤ Eight.chosen.marker s U) :
    HasSum (pairTerm t X M) (Eight.total Eight.allCount X t M) := by
  obtain ⟨T,V,w,x,reg,hx,pos,le,_,e,_⟩ := used_regular h
  rw [← e,pairTerm_weighed]
  exact reg.raw_sum hx le_rfl hX fun U ↦ (hM U).trans (Eight.marker_mono pos.le le U).2

theorem used_sum_W (h : Used s t) (hX : LinearWeight X)
    (hM : ∀ U, |M U| ≤ Eight.chosen.marker s U) :
    HasSum (lastTerm t X M) (Eight.total Eight.blueCount X t M) := by
  obtain ⟨T,V,w,x,reg,hx,pos,le,_,e,_⟩ := used_regular h
  rw [← e,lastTerm_weighed]
  exact reg.raw_sum hx Eight.blue_sub hX fun U ↦ (hM U).trans (Eight.marker_mono pos.le le U).2

theorem used_pos (h : Used s t) : 0 < s := by
  obtain ⟨_,_,_,_,_,_,pos,_⟩ := used_regular h
  exact pos

/-- At the points (s,t) that are used all sums A_𝐗(M) and W_𝐗(M) converge absolutely. -/
theorem used_converges (h : Used s t) (hX : Grows X) : Converges s t X := fun _ hM ↦
  have b := observable_le (used_pos h).le le_rfl hM
  ⟨(used_sum_A h hX.linear b).summable.abs,(used_sum_W h hX.linear b).summable.abs⟩

private theorem vector_congr {F G : (Forest → ℝ) → ℝ} (h : ∀ M ∈ observables s, F M = G M) :
    vector s F = vector s G := by
  simp only [observables,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
    forall_eq] at h
  obtain ⟨a,b,c,d,e,f⟩ := h
  simp only [vector,a,b,c,d,e,f]

/-- The vector A_𝐗 is the one of the library. -/
theorem used_vecA (h : Used s t) (hX : LinearWeight X) :
    vecA s t X = Eight.six Eight.allCount X s t :=
  (vector_congr fun _ hM ↦
    (used_sum_A h hX (observable_le (used_pos h).le le_rfl hM)).tsum_eq).trans (vector_eq s _)

/-- The vector W_𝐗 is the one of the library. -/
theorem used_vecW (h : Used s t) (hX : LinearWeight X) :
    vecW s t X = Eight.six Eight.blueCount X s t :=
  (vector_congr fun _ hM ↦
    (used_sum_W h hX (observable_le (used_pos h).le le_rfl hM)).tsum_eq).trans (vector_eq s _)

end

/-! ### The limit at the end of the curve -/

section
variable {s : ℝ} {X : Forest → ℝ}

private theorem term_bound {M : Forest → ℝ} {y : ℝ} (hy : y ∈ Ioo 0 y₀)
    (hM : ∀ U, |M U| ≤ Eight.chosen.marker y₀ U) (p : Forest × Forest) :
    |pairTerm (θ y) X M p| ≤ |pairTerm τ X (mₛ y₀) p| := by
  have a := θ_pos (Ioo_subset_Ioc_self hy)
  have b : θ y ≤ τ := (turn.regular.upper turn.flat.continuousWithinAt hy).le
  have m : |M p.2| ≤ |mₛ y₀ p.2| := by
    rw [mₛ_eq]
    exact (hM p.2).trans (le_abs_self _)
  have w := ω_nonneg p.1 p.2
  have l := pow_le_pow_left₀ a.le b (nodes p.1 + nodes p.2)
  have r := pow_nonneg τ_pos.le (nodes p.1 + nodes p.2)
  rw [pairTerm_abs,pairTerm_abs,abs_of_pos a,abs_of_pos τ_pos]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right l w) (abs_nonneg _)) m
    (abs_nonneg _) (mul_nonneg (mul_nonneg r w) (abs_nonneg _))

private theorem limit_sum (hX : RootBounded X) {f : ℝ → Forest × Forest → ℝ}
    (cont : ∀ p, ContinuousWithinAt (fun y ↦ f y p) (Iio y₀) y₀)
    (bound : ∀ y ∈ Ioo 0 y₀, ∀ p, |f y p| ≤ |pairTerm τ X (mₛ y₀) p|) :
    ContinuousWithinAt (fun y ↦ ∑' p, f y p) (Iio y₀) y₀ := by
  have mem : mₛ y₀ ∈ observables y₀ := by simp [observables]
  have sum := (convergence_end y₀_pos le_rfl hX (mₛ y₀) mem).1
  refine tendsto_tsum_of_dominated_convergence (f := f) (g := f y₀) sum cont ?_
  filter_upwards [Ioo_mem_nhdsLT y₀_pos] with y hy p
  rw [Real.norm_eq_abs]
  exact bound y hy p

/-- Let |𝐗(T)| ≤ 𝖼(1+k(T)), and let M_y be functions with |M_y| ≤ m_{y₀} that depend continuously on
y at y₀. Then A_𝐗(M_y), taken at t = θ(y), tends to its value at the end of the curve. -/
theorem limit_A (hX : RootBounded X) {M : ℝ → Forest → ℝ}
    (cont : ∀ U, ContinuousWithinAt (fun y ↦ M y U) (Iio y₀) y₀)
    (bound : ∀ y ∈ Ioo 0 y₀, ∀ U, |M y U| ≤ Eight.chosen.marker y₀ U) :
    ContinuousWithinAt (fun y ↦ A (θ y) X (M y)) (Iio y₀) y₀ :=
  limit_sum hX (f := fun y ↦ pairTerm (θ y) X (M y))
    (fun p ↦ (((turn.flat.continuousWithinAt.pow (nodes p.1 + nodes p.2)).mul_const
      (ω p.1 p.2)).mul_const (X p.1)).mul (cont p.2))
    fun y hy p ↦ term_bound hy (bound y hy) p

/-- The same limit for W_𝐗(M_y). -/
theorem limit_W (hX : RootBounded X) {M : ℝ → Forest → ℝ}
    (cont : ∀ U, ContinuousWithinAt (fun y ↦ M y U) (Iio y₀) y₀)
    (bound : ∀ y ∈ Ioo 0 y₀, ∀ U, |M y U| ≤ Eight.chosen.marker y₀ U) :
    ContinuousWithinAt (fun y ↦ W (θ y) X (M y)) (Iio y₀) y₀ :=
  limit_sum hX (f := fun y ↦ lastTerm (θ y) X (M y))
    (fun p ↦ (((turn.flat.continuousWithinAt.pow (nodes p.1 + nodes p.2)).mul_const
      (Bₜ p.1 p.2 * σ p.1.mirror * σ p.2)).mul_const (X p.1)).mul (cont p.2))
    fun y hy p ↦ (last_le _ _ _ p).trans (term_bound hy (bound y hy) p)

private theorem strip_continuous (L U : Forest) :
    Continuous (fun s ↦ Eight.chosen.strip s L U) := by
  induction U with
  | nil => exact continuous_const
  | node H G _ ih =>
    exact continuous_const.add
      ((continuous_const.add (continuous_const.mul continuous_id')).mul ih)

private theorem min_continuous (s : ℝ) : Continuous (fun y : ℝ ↦ min s y) :=
  continuous_const.min continuous_id

private theorem left_vector (hs : 0 < s) {F : ℝ → (Forest → ℝ) → ℝ}
    (h : ∀ M : ℝ → Forest → ℝ, (∀ U, ContinuousWithinAt (fun y ↦ M y U) (Iio y₀) y₀) →
      (∀ y ∈ Ioo 0 y₀, ∀ U, |M y U| ≤ Eight.chosen.marker y₀ U) →
      ContinuousWithinAt (fun y ↦ F y (M y)) (Iio y₀) y₀) :
    LeftSix y₀ (fun y ↦ vector (min s y) (F y)) := by
  have bound (M : ℝ → Forest → ℝ) (mem : ∀ y, M y ∈ observables (min s y)) :
      ∀ y ∈ Ioo 0 y₀, ∀ U, |M y U| ≤ Eight.chosen.marker y₀ U := fun y hy U ↦
    observable_le (lt_min hs hy.1).le ((min_le_right _ _).trans hy.2.le) (mem y) U
  have o (L : Forest) (mem : ∀ y, one L ∈ observables (min s y)) :=
    h (fun _ ↦ one L) (fun _ ↦ continuousWithinAt_const) (bound _ mem)
  have m := h (fun y ↦ mₛ (min s y)) (fun U ↦ by
    simp only [mₛ_eq]
    exact ((Eight.marker_cont U).comp (min_continuous s)).continuousWithinAt)
    (bound _ fun y ↦ by simp [observables])
  have l (L : Forest) (hL : L = Eight.leaf ∨ L = Eight.twig ∨ L = Eight.two)
      (mem : ∀ y, S (min s y) L ∈ observables (min s y)) :=
    h (fun y ↦ S (min s y) L) (fun U ↦ by
      simp only [S_eq hL]
      exact ((strip_continuous L U).comp (min_continuous s)).continuousWithinAt) (bound _ mem)
  exact ((o .nil fun y ↦ by simp [observables]).prodMk
      ((o Eight.leaf fun y ↦ by simp [observables]).prodMk m)).prodMk
    ((l Eight.leaf (.inl rfl) fun y ↦ by simp [observables]).prodMk
      ((l Eight.twig (.inr (.inl rfl)) fun y ↦ by simp [observables]).prodMk
        (l Eight.two (.inr (.inr rfl)) fun y ↦ by simp [observables])))

/-- Let 0 < s and |𝐗(T)| ≤ 𝖼(1+k(T)). As y increases to y₀, the vector A_𝐗 at the point
(min(s,y),θ(y)) tends to its value for y = y₀, which for s ≤ y₀ is the vector at (s,τ). -/
theorem left_vecA (hs : 0 < s) (hX : RootBounded X) :
    LeftSix y₀ (fun y ↦ vecA (min s y) (θ y) X) :=
  left_vector hs (F := fun y ↦ A (θ y) X) fun _ c b ↦ limit_A hX c b

/-- The same limit for the vector W_𝐗. -/
theorem left_vecW (hs : 0 < s) (hX : RootBounded X) :
    LeftSix y₀ (fun y ↦ vecW (min s y) (θ y) X) :=
  left_vector hs (F := fun y ↦ W (θ y) X) fun _ c b ↦ limit_W hX c b

/-- The same limit for the number A_𝐗(1). -/
theorem left_one (hX : RootBounded X) :
    ContinuousWithinAt (fun y ↦ A (θ y) X (fun _ ↦ 1)) (Iio y₀) y₀ :=
  limit_A hX (M := fun _ _ ↦ 1) (fun _ ↦ continuousWithinAt_const)
    fun _ _ U ↦ one_le_marker y₀_pos.le U

/-- The points (min(s,y),θ(y)) tend to their value for y = y₀. -/
theorem left_point (s : ℝ) :
    ContinuousWithinAt (fun y ↦ ((min s y,θ y) : ℝ × ℝ)) (Iio y₀) y₀ :=
  (min_continuous s).continuousWithinAt.prodMk turn.flat.continuousWithinAt

/-- The explicit vectors Z and C at the points (min(s,y),θ(y)) tend to their values for y = y₀. -/
theorem left_small (s : ℝ) :
    LeftSix y₀ (fun y ↦ vecZ (min s y) (θ y)) ∧ LeftSix y₀ (fun y ↦ vecC (min s y) (θ y)) := by
  have sm : min s y₀ ≤ 1 := (min_le_right _ _).trans turn.small
  obtain ⟨z,c⟩ := Eight.source_smooth (z := ((min s y₀,θ y₀) : ℝ × ℝ)) (s := Prod.fst)
    (t := Prod.snd) contDiffAt_fst contDiffAt_snd sm turn.size_pos.le turn.upper
  simp only [vecZ_eq,vecC_eq]
  exact ⟨z.pack.continuousAt.comp_continuousWithinAt (f := fun y ↦ (min s y,θ y)) (left_point s),
    c.pack.continuousAt.comp_continuousWithinAt (f := fun y ↦ (min s y,θ y)) (left_point s)⟩

/-- An equation between vectors that holds on the curve also holds at its end, if both sides have
the limits above. -/
theorem end_vector (F G : ℝ → ℝ → Six) (hs : 0 < s) (le : s ≤ y₀)
    (f : LeftSix y₀ (fun y ↦ F (min s y) (θ y))) (g : LeftSix y₀ (fun y ↦ G (min s y) (θ y)))
    (h : ∀ s' t, Used s' t → F s' t = G s' t) : F s τ = G s τ := by
  have e : F (min s y₀) (θ y₀) = G (min s y₀) (θ y₀) := f.eq g (by
    filter_upwards [Ioo_mem_nhdsLT y₀_pos] with y hy
    exact h _ _ (used_curve hs hy))
  rw [min_eq_left le] at e
  exact e

/-- The same for an equation between numbers. -/
theorem end_number (F G : ℝ → ℝ → ℝ) (hs : 0 < s) (le : s ≤ y₀)
    (f : ContinuousWithinAt (fun y ↦ F (min s y) (θ y)) (Iio y₀) y₀)
    (g : ContinuousWithinAt (fun y ↦ G (min s y) (θ y)) (Iio y₀) y₀)
    (h : ∀ s' t, Used s' t → F s' t = G s' t) : F s τ = G s τ := by
  have near : (fun y ↦ F (min s y) (θ y)) =ᶠ[𝓝[<] y₀] fun y ↦ G (min s y) (θ y) := by
    filter_upwards [Ioo_mem_nhdsLT y₀_pos] with y hy
    exact h _ _ (used_curve hs hy)
  have e : F (min s y₀) (θ y₀) = G (min s y₀) (θ y₀) :=
    tendsto_nhds_unique f.tendsto (g.tendsto.congr' near.symm)
  rw [min_eq_left le] at e
  exact e

end

/-! ### The vectors of the small forests -/

theorem one_forest (F : Forest) : RootBounded (one F) := by
  refine ⟨1,fun T ↦ ?_⟩
  have b : |one F T| ≤ 1 := by
    unfold one
    split_ifs <;> simp
  rw [one_mul]
  exact b.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))

section
variable {s t : ℝ}

private theorem used_small (h : Used s t) :
    vecA s t (one .nil) = pureSix s t ∧ vecW s t (one Eight.leaf) = leafSix s t ∧
    vecA s t (one Eight.leaf) = oneSix s t ∧ vecW s t (one Eight.twig) = twigSix s t ∧
    vecW s t (one Eight.two) = twoSix s t := by
  obtain ⟨T,V,w,x,reg,hx,pos,le,sm,e,hi⟩ := used_regular h
  have q := reg.small_shapes hx pos le sm (e.trans_lt hi)
  rw [e] at q
  obtain ⟨a,b,c,d,f⟩ := q
  have g (F : Forest) : LinearWeight (one F) := (one_forest F).grows.linear
  exact ⟨(used_vecA h (g _)).trans a,(used_vecW h (g _)).trans b,(used_vecA h (g _)).trans c,
    (used_vecW h (g _)).trans d,(used_vecW h (g _)).trans f⟩

private theorem left_shapes (s : ℝ) :
    LeftSix y₀ (fun y ↦ pureSix (min s y) (θ y)) ∧ LeftSix y₀ (fun y ↦ leafSix (min s y) (θ y)) ∧
    LeftSix y₀ (fun y ↦ oneSix (min s y) (θ y)) ∧ LeftSix y₀ (fun y ↦ twigSix (min s y) (θ y)) ∧
    LeftSix y₀ (fun y ↦ twoSix (min s y) (θ y)) := by
  have sm : min s y₀ ≤ 1 := (min_le_right _ _).trans turn.small
  have f (B : ℝ × ℝ → Six) (h : Eight.SmoothSix ((min s y₀,θ y₀) : ℝ × ℝ) B) :
      LeftSix y₀ (fun y ↦ B (min s y,θ y)) :=
    h.pack.continuousAt.comp_continuousWithinAt (f := fun y ↦ (min s y,θ y)) (left_point s)
  have hs : ContDiffAt ℝ 3 (Prod.fst : ℝ × ℝ → ℝ) (min s y₀,θ y₀) := contDiffAt_fst
  have ht : ContDiffAt ℝ 3 (Prod.snd : ℝ × ℝ → ℝ) (min s y₀,θ y₀) := contDiffAt_snd
  have h : ContDiffAt ℝ 2 (Prod.snd : ℝ × ℝ → ℝ) (min s y₀,θ y₀) := contDiffAt_snd
  have p := Eight.pure_smooth hs ht sm turn.size_pos.le turn.upper
  have a := Eight.smooth_unit.restore h (p.of_le (by norm_num))
  have b := a.scale h
  have c := b.restore h (h.mul (Eight.cut_smooth hs ht sm turn.size_pos.le turn.upper))
  have d := ((a.cat b).scale (contDiffAt_const (c := Eight.chosen.y))).withStart h 0
  exact ⟨f (fun z ↦ pureSix z.1 z.2) a,f (fun z ↦ leafSix z.1 z.2) b,
    f (fun z ↦ oneSix z.1 z.2) c,f (fun z ↦ twigSix z.1 z.2) d,
    f (fun z ↦ twoSix z.1 z.2) (c.scale h)⟩

/-- The explicit vectors in `KernelDefinitions` are the vectors A_∅, W_•, A_•, W_{•(•)} and W_{••}
of convergent sums, at all points (s,t) that are used and at the end of the curve. -/
theorem small_forests (h : Used s t ∨ AtEnd s t) :
    (∀ F, Converges s t (one F)) ∧
    vecA s t (one .nil) = pureSix s t ∧ vecW s t (one Eight.leaf) = leafSix s t ∧
    vecA s t (one Eight.leaf) = oneSix s t ∧ vecW s t (one Eight.twig) = twigSix s t ∧
    vecW s t (one Eight.two) = twoSix s t := by
  rcases h with h|⟨pos,le,rfl⟩
  · exact ⟨fun F ↦ used_converges h (one_forest F).grows,used_small h⟩
  obtain ⟨a,b,c,d,e⟩ := left_shapes s
  have l (F : Forest) := left_vecA pos (one_forest F)
  have r (F : Forest) := left_vecW pos (one_forest F)
  exact ⟨fun F ↦ convergence_end pos le (one_forest F),
    end_vector (fun s t ↦ vecA s t (one .nil)) pureSix pos le (l _) a
      fun _ _ u ↦ (used_small u).1,
    end_vector (fun s t ↦ vecW s t (one Eight.leaf)) leafSix pos le (r _) b
      fun _ _ u ↦ (used_small u).2.1,
    end_vector (fun s t ↦ vecA s t (one Eight.leaf)) oneSix pos le (l _) c
      fun _ _ u ↦ (used_small u).2.2.1,
    end_vector (fun s t ↦ vecW s t (one Eight.twig)) twigSix pos le (r _) d
      fun _ _ u ↦ (used_small u).2.2.2.1,
    end_vector (fun s t ↦ vecW s t (one Eight.two)) twoSix pos le (r _) e
      fun _ _ u ↦ (used_small u).2.2.2.2⟩

end

/-- info: 'PaperLower.used_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms used_regular
/-- info: 'PaperLower.used_vecA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms used_vecA
/-- info: 'PaperLower.used_vecW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms used_vecW
/-- info: 'PaperLower.limit_A' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms limit_A
/-- info: 'PaperLower.limit_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms limit_W
/-- info: 'PaperLower.end_vector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms end_vector
/-- info: 'PaperLower.small_forests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms small_forests

end
end PaperLower
