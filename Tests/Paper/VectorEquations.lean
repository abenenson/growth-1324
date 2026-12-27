import Tests.Paper.EquationRange
import Tests.Paper.DirectionVector

/-! # Appendices D.1 and D.3, the equations (50), (51), (52) and (54)

Their labels are (eq:red), (eq:blue), (eq:child) and (eq:dot).

The points (s,t) are those of `EquationRange`: 0 < s < 1 and 0 < t < 1/10, the curve t = θ(y) with
0 < s ≤ y < y₀, and, for the first three equations, the end t = τ of the curve with 0 < s ≤ y₀. -/
namespace PaperLower
open Domino Domino.Motif Domino.Motif.Bind Domino.Checker.Direct.Cuts
open Domino.Motif.Eight (Six LinearWeight LeftSix unitSix leafSix twigSix twoSix)
open Set
noncomputable section

/-! ### Convergence of A_𝐗(1) -/

/-- The sum A_𝐗(1) converges absolutely where A_𝐗(m_s) does, because m_s ≥ 1. -/
theorem converges_one {s t : ℝ} {X : Forest → ℝ} (hs : 0 ≤ s) (h : Converges s t X) :
    Summable (fun p ↦ |pairTerm t X (fun _ ↦ 1) p|) := by
  have mem : mₛ s ∈ observables s := by simp [observables]
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun p ↦ ?_) (h (mₛ s) mem).1
  have m : |(1:ℝ)| ≤ |mₛ s p.2| := by
    rw [mₛ_eq]
    exact (one_le_marker hs p.2).trans (le_abs_self _)
  rw [pairTerm_abs,pairTerm_abs]
  exact mul_le_mul_of_nonneg_left m (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _)
    (ω_nonneg _ _)) (abs_nonneg _))

/-! ### The equation (50), (eq:red) -/

section
variable {s t : ℝ} {X : Forest → ℝ}

private theorem red_used (h : Used s t) (hX : LinearWeight X) :
    (hₛ s t - kₛ s t) * A t X (mₛ s) =
      jₛ s t (vecW s t X) - kₛ s t * A t X (fun _ ↦ 1) := by
  obtain ⟨T,V,w,x,reg,hx,pos,le,_,e,_⟩ := used_regular h
  have v := (reg.red hX hx pos le).value
  have o : Eight.chosen.marker 0 = fun _ ↦ 1 := funext fun U ↦ Eight.chosen.marker_zero U
  have b : A t X (fun _ ↦ 1) = Eight.total Eight.allCount X t (fun _ ↦ 1) :=
    (used_sum_A h hX (one_le_marker pos.le)).tsum_eq
  rw [e,← used_vecA h hX,← used_vecW h hX,o,← b] at v
  rw [hₛ_eq,jₛ_eq,kₛ_eq s t pos.ne']
  exact v

private theorem left_k (hs : 0 < s) :
    ContinuousWithinAt (fun y ↦ kₛ (min s y) (θ y)) (Iio y₀) y₀ := by
  have a : ContinuousWithinAt (fun y ↦ min s y) (Iio y₀) y₀ := (left_point s).fst
  have b : ContinuousWithinAt θ (Iio y₀) y₀ := (left_point s).snd
  exact ((b.mul continuousWithinAt_const).mul (continuousWithinAt_const.add a)).div a
    (lt_min hs y₀_pos).ne'

private theorem left_h (s : ℝ) :
    ContinuousWithinAt (fun y ↦ hₛ (min s y) (θ y)) (Iio y₀) y₀ := by
  have c : Continuous (fun z : ℝ × ℝ ↦ hₛ z.1 z.2) := by
    unfold hₛ c₁ c₂ c₃
    fun_prop
  exact c.continuousAt.comp_continuousWithinAt (f := fun y ↦ (min s y,θ y)) (left_point s)

private theorem left_j (s : ℝ) {F : ℝ → Six} (f : LeftSix y₀ F) :
    ContinuousWithinAt (fun y ↦ jₛ (min s y) (θ y) (F y)) (Iio y₀) y₀ := by
  have c : Continuous (fun z : (ℝ × ℝ) × Eight.Packed ↦
      jₛ z.1.1 z.1.2 (Eight.unpack z.2)) := by
    dsimp only [jₛ,c₁,c₂,c₃,Eight.unpack]
    fun_prop
  exact c.continuousAt.comp_continuousWithinAt
    (f := fun y ↦ (((min s y,θ y) : ℝ × ℝ),Eight.pack (F y))) ((left_point s).prodMk f)

/-- (50), (eq:red). At the end of the curve the function 𝐗 is bounded by a constant times 1 + k(T),
and at the other points by a constant times 1 + |T|. All sums in the equation converge. -/
theorem eq_red (h : (Used s t ∧ Grows X) ∨ (AtEnd s t ∧ RootBounded X)) :
    Converges s t X ∧ Summable (fun p ↦ |pairTerm t X (fun _ ↦ 1) p|) ∧
      (hₛ s t - kₛ s t) * A t X (mₛ s) =
        jₛ s t (vecW s t X) - kₛ s t * A t X (fun _ ↦ 1) := by
  rcases h with ⟨h,hX⟩|⟨⟨pos,le,rfl⟩,hX⟩
  · have k := used_converges h hX
    exact ⟨k,converges_one (used_pos h).le k,red_used h hX.linear⟩
  · have k := convergence_end pos le hX
    exact ⟨k,converges_one pos.le k,
      end_number (fun s t ↦ (hₛ s t - kₛ s t) * A t X (mₛ s))
        (fun s t ↦ jₛ s t (vecW s t X) - kₛ s t * A t X (fun _ ↦ 1)) pos le
        (((left_h s).sub (left_k pos)).mul (left_vecA pos hX).val)
        ((left_j s (left_vecW pos hX)).sub ((left_k pos).mul (left_one hX)))
        fun _ _ u ↦ red_used u hX.grows.linear⟩

end

/-! ### The equations (51), (eq:blue) and (52), (eq:child) -/

private theorem star_le (T : Forest) : |ϖstar T| ≤ 1 := by
  rw [ϖstar,ϖ_eq,abs_of_pos (Eight.positive _)]
  exact (Eight.price_range _).2

/-- The prices ϖ*(T) are bounded. -/
theorem star_bounded : RootBounded ϖstar := by
  refine ⟨1,fun T ↦ (star_le T).trans ?_⟩
  rw [one_mul]
  exact le_add_of_nonneg_right (Nat.cast_nonneg _)

section
variable {s t : ℝ}

private theorem blue_used (h : Used s t) :
    vecW s t (fun _ ↦ 1) =
      unitSix.plus (((vecA s t (fun _ ↦ 1)).cat (vecW s t ϖstar)).scale t) := by
  obtain ⟨T,V,w,x,reg,hx,pos,le,_,e,_⟩ := used_regular h
  have b := reg.blue hx pos.le le
  rw [e,← star_eq,← used_vecW h Eight.weight_one,← used_vecA h Eight.weight_one,
    ← used_vecW h star_bounded.grows.linear] at b
  rw [start_eq]
  exact b

private theorem child_used (h : Used s t) :
    vecW s t ϖstar = unitSix.plus ((((vecA s t (fun _ ↦ 1)).cat
      (((vecW s t ϖstar).scale priceX).plus (vecZ s t))).plus (vecC s t)).scale t) := by
  obtain ⟨T,V,w,x,reg,hx,pos,le,sm,e,hi⟩ := used_regular h
  have b := reg.weighted_list hx pos le sm (e.trans_lt hi)
  rw [e,Eight.childStep,← star_eq,← used_vecA h Eight.weight_one,
    ← used_vecW h star_bounded.grows.linear,← vecZ_eq,← vecC_eq,← priceX_eq] at b
  rw [start_eq]
  exact b

/-- The sums for 𝐗 = 1 and 𝐗 = ϖ* converge at all points (s,t) that are used. -/
theorem price_sums (h : Used s t ∨ AtEnd s t) :
    Converges s t (fun _ ↦ 1) ∧ Converges s t ϖstar := by
  rcases h with h|⟨pos,le,rfl⟩
  · exact ⟨used_converges h one_bounded.grows,used_converges h star_bounded.grows⟩
  · exact ⟨convergence_end pos le one_bounded,convergence_end pos le star_bounded⟩

/-- (51), (eq:blue), W = 𝐝 + t A ⊛ W^ϖ, where all sums converge. -/
theorem eq_blue (h : Used s t ∨ AtEnd s t) :
    (Converges s t (fun _ ↦ 1) ∧ Converges s t ϖstar) ∧
    vecW s t (fun _ ↦ 1) =
      unitSix.plus (((vecA s t (fun _ ↦ 1)).cat (vecW s t ϖstar)).scale t) := by
  refine ⟨price_sums h,?_⟩
  rcases h with h|⟨pos,le,rfl⟩
  · exact blue_used h
  have a := left_vecA pos one_bounded
  have b := left_vecW pos one_bounded
  have q := left_vecW pos star_bounded
  have d : LeftSix y₀ (fun _ ↦ unitSix) := continuousWithinAt_const
  exact end_vector (fun s t ↦ vecW s t (fun _ ↦ 1))
    (fun s t ↦ unitSix.plus (((vecA s t (fun _ ↦ 1)).cat (vecW s t ϖstar)).scale t)) pos le b
    (d.plus ((a.cat q).scale turn.flat.continuousWithinAt)) fun _ _ u ↦ blue_used u

/-- (52), (eq:child), W^ϖ = 𝐝 + t(A ⊛ (𝗑W^ϖ + Z) + C), where all sums converge. -/
theorem eq_child (h : Used s t ∨ AtEnd s t) :
    (Converges s t (fun _ ↦ 1) ∧ Converges s t ϖstar) ∧
    vecW s t ϖstar = unitSix.plus ((((vecA s t (fun _ ↦ 1)).cat
      (((vecW s t ϖstar).scale priceX).plus (vecZ s t))).plus (vecC s t)).scale t) := by
  refine ⟨price_sums h,?_⟩
  rcases h with h|⟨pos,le,rfl⟩
  · exact child_used h
  have a := left_vecA pos one_bounded
  have q := left_vecW pos star_bounded
  have d : LeftSix y₀ (fun _ ↦ unitSix) := continuousWithinAt_const
  have x : ContinuousWithinAt (fun _ : ℝ ↦ priceX) (Iio y₀) y₀ := continuousWithinAt_const
  exact end_vector (fun s t ↦ vecW s t ϖstar)
    (fun s t ↦ unitSix.plus ((((vecA s t (fun _ ↦ 1)).cat
      (((vecW s t ϖstar).scale priceX).plus (vecZ s t))).plus (vecC s t)).scale t)) pos le q
    (d.plus (((a.cat ((q.scale x).plus (left_small s).1)).plus (left_small s).2).scale
      turn.flat.continuousWithinAt)) fun _ _ u ↦ child_used u

end

/-! ### The equations (54), (eq:dot) -/

/-- μ*(T) = μ(T*), Section 5.4. -/
def μstar (c : ℝ) (T : Forest) : ℝ := μ c T.mirror

/-- The function ϖ*(μ* + ι) of the vector Ẇ^ϖ, Appendix D.3. -/
def dotPrice (c : ℝ) (T : Forest) : ℝ := ϖstar T * (μstar c T + ι c T)

private theorem μstar_eq (c : ℝ) : μstar c = Eight.mark law c := funext (μ_mirror c)

/-- The statistic of the single tree •H. -/
private def treeMark (c : ℝ) (H : Forest) : ℝ := Eight.mark law c (.node H .nil)

private theorem tree_statistic (c : ℝ) (H : Forest) : μstar c H + ι c H = treeMark c H := by
  have e := statistic_append c .nil H
  rw [μ_mirror c (Forest.join .nil (.node H .nil)),show μ c (Forest.mirror .nil) = 0 from rfl,
    zero_add] at e
  exact e.symm

private theorem dotPrice_eq (c : ℝ) : dotPrice c = Eight.inserted law c := by
  funext T
  rw [dotPrice,tree_statistic,star_eq]
  rfl

private theorem price_split (c : ℝ) :
    dotPrice c = fun T ↦ Eight.priced (Eight.mark law c) T + ϖstar T * ι c T := by
  funext T
  rw [dotPrice,μstar_eq,Eight.priced,star_eq]
  ring

private theorem weight_priced (c : ℝ) : LinearWeight (Eight.priced (Eight.mark law c)) := by
  obtain ⟨K,hK,b⟩ := Eight.weight_mark law c
  refine ⟨K,hK,fun p ↦ ?_⟩
  have l := star_le p.1
  rw [star_eq] at l
  rw [Eight.priced,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) l).trans (b p)

private theorem weight_ι (c : ℝ) : LinearWeight (fun T ↦ ϖstar T * ι c T) := by
  obtain ⟨K,hK,a⟩ := Eight.inserted_weight law c
  obtain ⟨L,hL,b⟩ := weight_priced c
  refine ⟨K + L,add_nonneg hK hL,fun p ↦ ?_⟩
  have e : ϖstar p.1 * ι c p.1 =
      Eight.inserted law c p.1 - Eight.priced (Eight.mark law c) p.1 := by
    rw [← dotPrice_eq,price_split]
    ring
  change |ϖstar p.1 * ι c p.1| ≤ _
  rw [e,add_mul]
  exact (abs_sub _ _).trans (add_le_add (a p) (b p))

private theorem linear_grows {X : Forest → ℝ} (h : LinearWeight X) : Grows X := by
  obtain ⟨K,_,b⟩ := h
  refine ⟨K,fun T ↦ (b (T,.nil)).trans_eq ?_⟩
  rw [show Motif.size (T,.nil) = nodes T from rfl,add_comm]

/-- The marks of a list T' •H with its price, less 𝗑, are cut into the marks of T', those of •H
and a term for the whole list. -/
private theorem extra_split (c : ℝ) :
    Eight.extraTest (Eight.mark law c) =
      Eight.outer (Eight.mark law c) (Eight.lastObs Eight.chosen) +
        Eight.outer (fun _ ↦ 1) (Eight.lastObs (Eight.lastPrices (treeMark c))) +
        Eight.wholeObs (Eight.wholePrices (Eight.mark law c)) := by
  funext T' H
  have r : Eight.lastObs Eight.chosen H = Eight.lastExtra H := rfl
  have l : Eight.lastObs (Eight.lastPrices (treeMark c)) H =
      Eight.lastExtra H * Eight.mark law c (.node H .nil) := Eight.last_probe _ H
  have w := Eight.whole_probe (Eight.mark law c) T' H
  have m := Eight.mark_append law c T' H
  change (Eight.lastExtra H + Eight.wholeExtra T' H) * Eight.mark law c (Eight.grow T' H) =
    Eight.mark law c T' * Eight.lastObs Eight.chosen H +
      1 * Eight.lastObs (Eight.lastPrices (treeMark c)) H +
      Eight.wholeObs (Eight.wholePrices (Eight.mark law c)) T' H
  rw [r,l,w,m]
  ring

/-- The vector Z' of the page is the one with the marks of the four small trees. -/
private theorem last_vector (c s t : ℝ) :
    Eight.lastLocal (Eight.lastPrices (treeMark c)) s t = vecZ' c s t := by
  obtain ⟨v₀,v₁,v₂,v₃⟩ := small_contributions c
  have m (H : Forest) : treeMark c H = μ c H.mirror + ι c H := (tree_statistic c H).symm
  have a : Eight.chosen.j * treeMark c .nil = (0.5161 - priceX) * c := by
    rw [m,v₀,show Eight.chosen.j = 0.5161 - priceX by norm_num [priceX,Eight.chosen]]
  have b : Eight.chosen.e * treeMark c Eight.leaf * Eight.chosen.y =
      (0.5684 - priceX) * 0.7651 * n₁ c := by
    rw [m,v₁,show Eight.chosen.e = 0.5684 - priceX by norm_num [priceX,Eight.chosen],
      show Eight.chosen.y = 0.7651 by norm_num [Eight.Weights.y,Eight.chosen]]
    ring
  have d : Eight.chosen.h * treeMark c Eight.twig * Eight.chosen.c =
      (0.6471 - priceX) * 0.7489 * n₂ c := by
    rw [m,v₂,show Eight.chosen.h = 0.6471 - priceX by norm_num [priceX,Eight.chosen],
      show Eight.chosen.c = 0.7489 by norm_num [Eight.Weights.c,Eight.chosen]]
    ring
  have e : Eight.chosen.b * treeMark c Eight.two * Eight.chosen.d =
      (0.6539 - priceX) * 0.6224 * n₃ c := by
    rw [m,v₃,show Eight.chosen.b = 0.6539 - priceX by norm_num [priceX,Eight.chosen],
      show Eight.chosen.d = 0.6224 by norm_num [Eight.Weights.d,Eight.chosen]]
    ring
  change (((unitSix.scale (Eight.chosen.j * treeMark c .nil)).plus
    ((leafSix s t).scale (Eight.chosen.e * treeMark c Eight.leaf * Eight.chosen.y))).plus
    ((twigSix s t).scale (Eight.chosen.h * treeMark c Eight.twig * Eight.chosen.c))).plus
    ((twoSix s t).scale (Eight.chosen.b * treeMark c Eight.two * Eight.chosen.d)) = _
  rw [a,b,d,e,vecZ']

/-- The vector C' of the page is the one with the marks of the three special lists. -/
private theorem whole_vector (c s t : ℝ) :
    Eight.wholeLocal (Eight.wholePrices (Eight.mark law c)) s t = vecC' c s t := by
  obtain ⟨v₁,v₂,v₃⟩ := special_statistics c
  rw [μ_mirror] at v₁ v₂ v₃
  have a : Eight.chosen.a * Eight.mark law c Eight.leaf = 0.2490 * c := by
    rw [v₁,show Eight.chosen.a = 0.2490 by norm_num [Eight.chosen]]
  have b : Eight.chosen.i * Eight.mark law c Eight.twig * Eight.chosen.y =
      0.1805 * 0.7651 * n₁ c := by
    rw [v₂,show Eight.chosen.i = 0.1805 by norm_num [Eight.chosen],
      show Eight.chosen.y = 0.7651 by norm_num [Eight.Weights.y,Eight.chosen]]
    ring
  have d : Eight.chosen.o * Eight.mark law c Eight.two = 0.1063 * (2*c) := by
    rw [v₃,show Eight.chosen.o = 0.1063 by norm_num [Eight.chosen]]
  change ((Eight.pureSix s t).cat ((unitSix.scale
    (Eight.chosen.a * Eight.mark law c Eight.leaf)).plus ((leafSix s t).scale
      (Eight.chosen.i * Eight.mark law c Eight.twig * Eight.chosen.y)))).plus
    ((Eight.oneSix s t).cat (unitSix.scale
      (Eight.chosen.o * Eight.mark law c Eight.two))) = _
  rw [cat_scaled,a,b,d,vecC']

/-- Insert the first equation into the second one. -/
private theorem insert_dot {x t : ℝ} {A₁ A Q X Z Z₁ C₁ U W R : Six}
    (a : W = ((A₁.cat Q).plus (A.cat X)).scale t)
    (p : R = (W.scale x).plus ((((A₁.cat Z).plus (A.cat Z₁)).plus C₁).scale t))
    (b : X = R.plus U) :
    X = (((A₁.cat ((Q.scale x).plus Z)).plus ((A.cat X).scale x)).scale t).plus
      (U.plus (((A.cat Z₁).plus C₁).scale t)) := by
  rw [p,a] at b
  obtain ⟨x₁,x₂,x₃,x₄,x₅,x₆⟩ := X
  simp only [Six.plus,Six.scale,Six.cat,Six.mk.injEq] at b ⊢
  obtain ⟨b₁,b₂,b₃,b₄,b₅,b₆⟩ := b
  exact ⟨by linear_combination b₁,by linear_combination b₂,by linear_combination b₃,
    by linear_combination b₄,by linear_combination b₅,by linear_combination b₆⟩

private theorem start_zero (t : ℝ) (V : Six) : V.withStart 0 t = V.scale t := by
  simp only [Six.withStart,Six.scale,zero_add]

section
variable {s t : ℝ}

private theorem used_add (h : Used s t) {F G : Forest → ℝ} (hF : LinearWeight F)
    (hG : LinearWeight G) (hS : LinearWeight (fun T ↦ F T + G T)) :
    vecW s t (fun T ↦ F T + G T) = (vecW s t F).plus (vecW s t G) := by
  have k (M : Forest → ℝ) (hM : M ∈ observables s) :
      W t (fun T ↦ F T + G T) M = W t F M + W t G M := by
    have b := observable_le (used_pos h).le le_rfl hM
    have f := (used_sum_W h hF b).summable.hasSum
    have g := (used_sum_W h hG b).summable.hasSum
    refine (used_sum_W h hS b).summable.hasSum.unique ((f.add g).congr_fun fun p ↦ ?_)
    simp only [lastTerm]
    ring
  simp only [observables,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
    forall_eq] at k
  obtain ⟨a,b,c,d,e,f⟩ := k
  simp only [vecW,vector,Six.plus,a,b,c,d,e,f]

/-- (54), (eq:dot), with Ȧ = A_{μ*}, Ẇ = W_{μ*} and Ẇ^ϖ = W_{ϖ*(μ*+ι)}, for the points (s,t) before
the end of the curve. All sums in the two equations and in P converge. -/
theorem eq_dot (c : ℝ) (h : Used s t) :
    (∀ X ∈ ([fun _ ↦ 1,ϖstar,μstar c,dotPrice c,fun T ↦ ϖstar T * ι c T] :
      List (Forest → ℝ)), Converges s t X) ∧
    vecW s t (μstar c) = (((vecA s t (μstar c)).cat (vecW s t ϖstar)).plus
      ((vecA s t (fun _ ↦ 1)).cat (vecW s t (dotPrice c)))).scale t ∧
    vecW s t (dotPrice c) =
      ((((vecA s t (μstar c)).cat (((vecW s t ϖstar).scale priceX).plus (vecZ s t))).plus
        (((vecA s t (fun _ ↦ 1)).cat (vecW s t (dotPrice c))).scale priceX)).scale t).plus
        (P c s t) := by
  have w₁ : LinearWeight (fun _ ↦ 1) := Eight.weight_one
  have w₂ : LinearWeight ϖstar := star_bounded.grows.linear
  have w₃ : LinearWeight (μstar c) := by
    rw [μstar_eq]
    exact Eight.weight_mark law c
  have w₄ : LinearWeight (dotPrice c) := by
    rw [dotPrice_eq]
    exact Eight.inserted_weight law c
  have w₅ := weight_ι c
  have first : vecW s t (μstar c) = (((vecA s t (μstar c)).cat (vecW s t ϖstar)).plus
      ((vecA s t (fun _ ↦ 1)).cat (vecW s t (dotPrice c)))).scale t := by
    obtain ⟨T,V,w,x,reg,hx,pos,le,_,e,_⟩ := used_regular h
    have b := reg.marked_blue law c hx pos.le le
    rw [e,start_zero] at b
    rw [used_vecW h w₃,used_vecA h w₃,used_vecW h w₂,used_vecA h w₁,used_vecW h w₄,μstar_eq,
      dotPrice_eq,star_eq]
    exact b
  have priced : vecW s t (Eight.priced (Eight.mark law c)) =
      ((vecW s t (μstar c)).scale priceX).plus
        ((((vecA s t (μstar c)).cat (vecZ s t)).plus
          ((vecA s t (fun _ ↦ 1)).cat (vecZ' c s t))).plus (vecC' c s t) |>.scale t) := by
    obtain ⟨T,V,w,x,reg,hx,pos,le,sm,e,hi⟩ := used_regular h
    have hi' := e.trans_lt hi
    have j := ((reg.last_test hx pos le sm hi' (Eight.weight_mark law c) Eight.chosen).add
      (reg.last_test hx pos le sm hi' Eight.weight_one (Eight.lastPrices (treeMark c)))).add
      (reg.whole_test hx pos le sm hi' (Eight.wholePrices (Eight.mark law c)))
    rw [← extra_split] at j
    have q := reg.priced_split hx pos.le le (Eight.weight_mark law c) rfl j
    rw [e,last_vector,whole_vector,
      show Eight.lastLocal Eight.chosen s t = Eight.lastSix s t from rfl,← vecZ_eq,
      ← priceX_eq] at q
    rw [used_vecW h (weight_priced c),used_vecW h w₃,used_vecA h w₃,used_vecA h w₁,μstar_eq]
    exact q
  have total : vecW s t (dotPrice c) = (vecW s t (Eight.priced (Eight.mark law c))).plus
      (vecW s t (fun T ↦ ϖstar T * ι c T)) := by
    have k := w₄
    rw [price_split] at k ⊢
    exact used_add h (weight_priced c) w₅ k
  refine ⟨?_,first,insert_dot first priced total⟩
  intro X hX
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hX
  rcases hX with rfl|rfl|rfl|rfl|rfl
  · exact used_converges h (linear_grows w₁)
  · exact used_converges h (linear_grows w₂)
  · exact used_converges h (linear_grows w₃)
  · exact used_converges h (linear_grows w₄)
  · exact used_converges h (linear_grows w₅)

end

/-- info: 'PaperLower.eq_red' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_red
/-- info: 'PaperLower.eq_blue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_blue
/-- info: 'PaperLower.eq_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_child
/-- info: 'PaperLower.eq_dot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_dot

end
end PaperLower
