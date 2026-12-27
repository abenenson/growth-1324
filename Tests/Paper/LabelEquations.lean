import Growth1324.Lower.Analytic.Endpoint.EndpointSites
import Growth1324.Lower.Analytic.Labels.Equations.TriangularSolution
import Tests.Paper.LabelDivisors
import Tests.Paper.LabelRules
import Tests.Paper.VectorEquations

/-! # The linear equations for the vectors of a label

Appendix E.1, (57) and (58). The points (s,t) are those of `EquationRange`: 0 < s < 1 and 0 < t < 1/10, the curve t =
θ(y) with 0 < s ≤ y < y₀, and the end t = τ of the curve with 0 < s ≤ y₀. -/

namespace PaperLower
open Domino Domino.Motif Domino.Checker.Direct.Cuts Finset
open Domino.Motif.Eight (Six LeftSix unitSix pureSix leafSix oneSix twigSix twoSix zeroSix sumSix)
noncomputable section

/-! ### The known part B_G -/

/-- The vector Z of (52) if each special list H at the end counts N(H). -/
def vecZN (s t : ℝ) (N : Forest → ℝ) : Six :=
  (((unitSix.scale ((0.5161 - priceX) * N .nil)).plus
    ((leafSix s t).scale ((0.5684 - priceX) * N Eight.leaf * 0.7651))).plus
    ((twigSix s t).scale ((0.6471 - priceX) * N Eight.twig * 0.7489))).plus
    ((twoSix s t).scale ((0.6539 - priceX) * N Eight.two * 0.6224))

/-- The vector C of (52) if each of the lists •, •(•), •• counts with the factor N. -/
def vecCN (s t : ℝ) (N : Forest → ℝ) : Six :=
  ((pureSix s t).cat ((unitSix.scale (0.2490 * N Eight.leaf)).plus
    ((leafSix s t).scale (0.1805 * N Eight.twig * 0.7651)))).plus
    ((oneSix s t).scale (0.1063 * N Eight.two))

/-- For N = 1 these are the vectors Z and C. -/
theorem vecN_one (s t : ℝ) : vecZN s t (fun _ ↦ 1) = vecZ s t ∧ vecCN s t (fun _ ↦ 1) = vecC s t := by
  constructor
  · simp only [vecZN,vecZ,mul_one]
  · simp only [vecCN,vecC,mul_one]

/-- The function ϖ*𝟏^≥_G. -/
def pricedGe (G H : Forest) : ℝ := ϖstar H * oneGe G H

/-- B_G in (57) for G = •H' G'. It is
W_{𝐗⁼_G} + t ∑ A_{𝐗⁼_{G₂}} ⊛ W_{ϖ*𝟏^≥_{G₁}}, where the sum is over G = G₁G₂ with G₁ ≠ ∅.

For N^≥_{G,i}, which is `some i`, these are all terms. For 𝟏^≥_G, which is `none`, the term with G₁ = G and G₂ = ∅
contains the unknown vectors and is left out of the sum. Its known part, by (52) with 𝟏^≥_G, is
t² A_∅ ⊛ (A_{𝟏⁼_{G'}} ⊛ Z[𝟏⁼_{H'}] + ∑ A_{𝟏⁼_{G₂}} ⊛ Z[𝟏^≥_{G₁}] + C[𝟏^≥_G]).
Here Z[N] and C[N] are `vecZN` and `vecCN`. They contain only the values of N at the lists ∅, •, •(•) and ••. So no
vector of a function 𝐗^≥_G occurs here. -/
def knownB : Option ℕ → Forest → Forest → ℝ → ℝ → Six
  | none, H', G', s, t =>
    ((vecW s t (oneEq (.node H' G'))).plus
      ((sumSix ((cuts (.node H' G')).erase (.node H' G',.nil)) fun p ↦
        (vecA s t (oneEq p.2)).cat (vecW s t (pricedGe p.1))).scale t)).plus
      (((vecA s t (one .nil)).cat
        ((((vecA s t (oneEq G')).cat (vecZN s t (oneEq H'))).plus
          (sumSix (cuts (.node H' G')) fun p ↦ (vecA s t (oneEq p.2)).cat (vecZN s t (oneGe p.1)))).plus
          (vecCN s t (oneGe (.node H' G'))))).scale (t^2))
  | some i, H', G', s, t =>
    (vecW s t (Neq (.node H' G') i)).plus
      ((sumSix (cuts (.node H' G')) fun p ↦
        (vecA s t (Neq p.2 i)).cat (vecW s t (pricedGe p.1))).scale t)

/-- In the sum for 𝟏^≥_G all labels G₁ are smaller than G. -/
theorem cut_smaller {G G₁ G₂ : Forest} (h : (G₁,G₂) ∈ (cuts G).erase (G,.nil)) : nodes G₁ < nodes G := by
  obtain ⟨ne,m⟩ := mem_erase.mp h
  exact Eight.other_smaller (mem_erase.mpr ⟨ne,(mem_filter.mp m).1⟩)

/-- ε in (57), 1 for the functions 𝟏^≥_G and 0 for N^≥_{G,i}. -/
def switch : Option ℕ → ℝ
  | none => 1
  | some _ => 0

/-! ### Convergence -/

theorem Xeq_bounded (k : Option ℕ) (G : Forest) : RootBounded (Xeq k G) := by
  refine ⟨1,fun T ↦ ?_⟩
  rw [Xeq_eq,one_mul,← cutCount_eq]
  exact Eight.label_bound k false G T

theorem Xge_bounded (k : Option ℕ) {G : Forest} (hG : G ≠ .nil) : RootBounded (Xge k G) := by
  refine ⟨1,fun T ↦ ?_⟩
  rw [Xge_eq k hG,one_mul,← cutCount_eq]
  exact Eight.label_bound k true G T

theorem ϖstar_range (T : Forest) : 0 < ϖstar T ∧ ϖstar T ≤ 1 := by
  rw [ϖstar,ϖ_eq]
  exact ⟨Eight.positive _,(Eight.price_range _).2⟩

theorem pricedGe_bounded {G : Forest} (hG : G ≠ .nil) : RootBounded (pricedGe G) := by
  obtain ⟨C,h⟩ := Xge_bounded none hG
  refine ⟨C,fun T ↦ ?_⟩
  rw [pricedGe,abs_mul,abs_of_pos (ϖstar_range T).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (ϖstar_range T).2).trans (h T)

/-- All sums converge at the points that are used and at the end of the curve. -/
theorem label_converges {s t : ℝ} (h : Used s t ∨ AtEnd s t) {X : Forest → ℝ} (hX : RootBounded X) :
    Converges s t X := by
  rcases h with h|⟨pos,le,rfl⟩
  · exact used_converges h hX.grows
  · exact convergence_end pos le hX

/-! ### The vectors of the library -/

private theorem price_j : 0.5161 - priceX = Eight.chosen.j := by norm_num [priceX,Eight.chosen]
private theorem price_e : 0.5684 - priceX = Eight.chosen.e := by norm_num [priceX,Eight.chosen]
private theorem price_h : 0.6471 - priceX = Eight.chosen.h := by norm_num [priceX,Eight.chosen]
private theorem price_b : 0.6539 - priceX = Eight.chosen.b := by norm_num [priceX,Eight.chosen]
private theorem price_a : (0.2490 : ℝ) = Eight.chosen.a := by norm_num [Eight.chosen]
private theorem price_i : (0.1805 : ℝ) = Eight.chosen.i := by norm_num [Eight.chosen]
private theorem price_o : (0.1063 : ℝ) = Eight.chosen.o := by norm_num [Eight.chosen]
private theorem price_y : (0.7651 : ℝ) = Eight.chosen.y := by norm_num [Eight.Weights.y,Eight.chosen]
private theorem price_c : (0.7489 : ℝ) = Eight.chosen.c := by norm_num [Eight.Weights.c,Eight.chosen]
private theorem price_d : (0.6224 : ℝ) = Eight.chosen.d := by norm_num [Eight.Weights.d,Eight.chosen]

theorem vecZN_eq (s t : ℝ) (N : Forest → ℝ) :
    vecZN s t N = Eight.lastLocal (Eight.lastPrices N) s t := by
  rw [vecZN,price_j,price_e,price_h,price_b,price_y,price_c,price_d]
  rfl

theorem vecCN_eq (s t : ℝ) (N : Forest → ℝ) :
    vecCN s t N = Eight.wholeLocal (Eight.wholePrices N) s t := by
  rw [vecCN,Eight.wholeLocal,cat_scaled,price_a,price_i,price_o,price_y]
  rfl

private theorem cat_zero (A : Six) : A.cat zeroSix = zeroSix := by
  simp [Six.cat,zeroSix]

private theorem zero_cat (A : Six) : zeroSix.cat A = zeroSix := by
  simp [Six.cat,zeroSix]

private theorem plus_zero (A : Six) : A.plus zeroSix = A := by
  simp [Six.plus,zeroSix]

private theorem sum_congr_six {I : Finset (Forest × Forest)} {V U : Forest × Forest → Six}
    (h : ∀ p ∈ I, V p = U p) : sumSix I V = sumSix I U :=
  congrArg Eight.unpack (sum_congr rfl fun p hp ↦ congrArg Eight.pack (h p hp))

/-- A cut with G₁ = ∅ adds nothing to the sums of the library. -/
private theorem sum_nonempty (I : Finset (Forest × Forest)) {V : Forest × Forest → Six}
    (h : ∀ p, p.1 = .nil → V p = zeroSix) : sumSix (I.filter fun p ↦ p.1 ≠ .nil) V = sumSix I V := by
  refine congrArg Eight.unpack (sum_filter_of_ne fun p _ ne e ↦ ne ?_)
  rw [h p e]
  rfl

private theorem erase_cuts (G : Forest) (q : Forest × Forest) :
    (cuts G).erase q = ((Eight.splits G).toFinset.erase q).filter fun p ↦ p.1 ≠ .nil := by
  ext p
  simp only [cuts,mem_erase,mem_filter,and_assoc]

private theorem lastPrices_zero (s t : ℝ) :
    Eight.lastLocal (Eight.lastPrices (Eight.uEvent true .nil)) s t = zeroSix := by
  simp [Eight.lastLocal,Eight.lastPrices,empty_cut,Six.scale,Six.plus,zeroSix]

section
variable {s t : ℝ}

theorem label_exact (h : Used s t) (k : Option ℕ) (G : Forest) :
    vecA s t (Xeq k G) = Eight.stateA k false G s t ∧
      vecW s t (Xeq k G) = Eight.stateW k false G s t := by
  rw [used_vecA h (Xeq_bounded k G).grows.linear,used_vecW h (Xeq_bounded k G).grows.linear,
    funext (Xeq_eq k G)]
  exact ⟨rfl,rfl⟩

theorem label_ge (h : Used s t) (k : Option ℕ) {G : Forest} (hG : G ≠ .nil) :
    vecA s t (Xge k G) = Eight.stateA k true G s t ∧
      vecW s t (Xge k G) = Eight.stateW k true G s t := by
  rw [used_vecA h (Xge_bounded k hG).grows.linear,used_vecW h (Xge_bounded k hG).grows.linear,
    funext (Xge_eq k hG)]
  exact ⟨rfl,rfl⟩

theorem label_priced (h : Used s t) {G : Forest} (hG : G ≠ .nil) :
    vecW s t (pricedGe G) = Eight.stateK none true G s t := by
  have e : pricedGe G = Eight.priced (Eight.labelObs none true G) := by
    funext H
    rw [pricedGe,star_eq,oneGe_eq hG]
    rfl
  rw [used_vecW h (pricedGe_bounded hG).grows.linear,e]
  rfl

theorem label_empty (h : Used s t) : vecA s t (one .nil) = pureSix s t :=
  (small_forests (.inl h)).2.1

private theorem inside_eq (h : Used s t) (k : Option ℕ) {p : Forest × Forest} (hp : p.1 ≠ .nil) :
    (vecA s t (Xeq k p.2)).cat (vecW s t (pricedGe p.1)) = Eight.inside k s t p := by
  rw [(label_exact h k p.2).1,label_priced h hp,Eight.inside]

private theorem inside_nil (k : Option ℕ) (s t : ℝ) {p : Forest × Forest} (hp : p.1 = .nil) :
    Eight.inside k s t p = zeroSix := by
  rw [Eight.inside,hp,Eight.empty_promoted,cat_zero]

/-- B_G is the source vector of the library. -/
theorem knownB_eq (h : Used s t) (k : Option ℕ) (H' G' : Forest) :
    knownB k H' G' s t = Eight.sourceVector k G' H' s t := by
  have ne : Forest.node H' G' ≠ .nil := fun e ↦ nomatch e
  cases k with
  | some i =>
    have cut : sumSix (cuts (.node H' G')) (fun p ↦
        (vecA s t (Xeq (some i) p.2)).cat (vecW s t (pricedGe p.1))) =
        sumSix (Eight.splits (.node H' G')).toFinset (Eight.inside (some i) s t) :=
      (sum_congr_six fun p hp ↦ inside_eq h (some i) (mem_filter.mp hp).2).trans
        (sum_nonempty _ fun _ ↦ inside_nil (some i) s t)
    change (vecW s t (Xeq (some i) (.node H' G'))).plus
      ((sumSix (cuts (.node H' G')) fun p ↦
        (vecA s t (Xeq (some i) p.2)).cat (vecW s t (pricedGe p.1))).scale t) = _
    rw [(label_exact h (some i) _).2,cut]
    change _ = Six.plus _ (zeroSix.cat _)
    rw [zero_cat,plus_zero]
    rfl
  | none =>
    have cut : sumSix ((cuts (.node H' G')).erase (.node H' G',.nil)) (fun p ↦
        (vecA s t (Xeq none p.2)).cat (vecW s t (pricedGe p.1))) =
        sumSix ((Eight.splits (.node H' G')).toFinset.erase (.node H' G',.nil))
          (Eight.inside none s t) := by
      rw [erase_cuts]
      exact (sum_congr_six fun p hp ↦ inside_eq h none (mem_filter.mp hp).2).trans
        (sum_nonempty _ fun _ ↦ inside_nil none s t)
    have last : sumSix (cuts (.node H' G')) (fun p ↦
        (vecA s t (Xeq none p.2)).cat (vecZN s t (oneGe p.1))) =
        sumSix (Eight.splits (.node H' G')).toFinset (Eight.cutVector none s t) := by
      refine (sum_congr_six fun p hp ↦ ?_).trans (sum_nonempty _ fun p hp ↦ ?_)
      · rw [(label_exact h none p.2).1,vecZN_eq,funext (oneGe_eq (mem_filter.mp hp).2),Eight.cutVector]
      · rw [Eight.cutVector,hp,lastPrices_zero,cat_zero]
    have first : (vecA s t (Xeq none G')).cat (vecZN s t (oneEq H')) = Eight.endVector none G' H' s t := by
      rw [(label_exact h none G').1,vecZN_eq,funext (oneEq_eq H'),Eight.endVector]
    have whole : vecCN s t (Xge none (.node H' G')) = Eight.wholeLocal
        (Eight.wholePrices (Eight.labelObs none true (.node H' G'))) s t := by
      rw [vecCN_eq,funext (Xge_eq none ne)]
    change ((vecW s t (Xeq none (.node H' G'))).plus
      ((sumSix ((cuts (.node H' G')).erase (.node H' G',.nil)) fun p ↦
        (vecA s t (Xeq none p.2)).cat (vecW s t (pricedGe p.1))).scale t)).plus
      (((vecA s t (one .nil)).cat
        ((((vecA s t (Xeq none G')).cat (vecZN s t (oneEq H'))).plus
          (sumSix (cuts (.node H' G')) fun p ↦
            (vecA s t (Xeq none p.2)).cat (vecZN s t (oneGe p.1)))).plus
          (vecCN s t (Xge none (.node H' G'))))).scale (t^2)) = _
    rw [(label_exact h none _).2,cut,label_empty h,first,last,whole]
    have twice (P K : Six) : (P.cat K).scale (t^2) = (P.scale t).cat (K.scale t) := by
      simp only [Six.cat,Six.scale,Six.mk.injEq]
      refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring
    rw [twice]
    rfl

private theorem same_transfer (e t : ℝ) (A W B P Q Z : Six) :
    Eight.transfer (Q.scale t) (P.scale (e*t)) (Z.scale t) B A W =
      (B.plus ((A.cat Q).scale t)).plus
        ((P.cat ((W.scale Eight.chosen.x).plus ((A.cat Z).scale t))).scale (e*t)) := by
  simp only [Eight.transfer,Six.scale,Six.plus,Six.cat,Six.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring

/-- The feedback vector of the library is ε t A_∅. -/
theorem feedback_eq (k : Option ℕ) (s t : ℝ) :
    Eight.feedbackBlock k s t = (pureSix s t).scale (switch k * t) := by
  cases k with
  | none =>
    rw [switch,one_mul]
    rfl
  | some i =>
    rw [switch,zero_mul]
    simp [Eight.feedbackBlock,Six.scale,zeroSix]

private theorem transfer_used (h : Used s t) (k : Option ℕ) (H' G' : Forest) :
    vecW s t (Xge k (.node H' G')) =
      ((knownB k H' G' s t).plus (((vecA s t (Xge k (.node H' G'))).cat (vecW s t ϖstar)).scale t)).plus
        (((vecA s t (one .nil)).cat (((vecW s t (Xge k (.node H' G'))).scale priceX).plus
          (((vecA s t (Xge k (.node H' G'))).cat (vecZ s t)).scale t))).scale (switch k * t)) := by
  have ne : Forest.node H' G' ≠ .nil := fun e ↦ nomatch e
  have price : vecW s t ϖstar = Eight.six Eight.blueCount Eight.chosen.blue s t := by
    rw [used_vecW h star_bounded.grows.linear,star_eq]
  rw [priceX_eq,← same_transfer,label_empty h,← feedback_eq,knownB_eq h,vecZ_eq,price,
    (label_ge h k ne).1,(label_ge h k ne).2]
  obtain ⟨T,V,w,x,reg,hx,pos,le,sm,e,up⟩ := used_regular h
  rw [← e]
  exact reg.transfer_eq hx pos le sm (e.trans_lt up) k G' H'

end

/-! ### The limits at the end of the curve -/

section
variable {s : ℝ}

private theorem left_congr {F G : ℝ → ℝ → Six} (pos : 0 < s)
    (f : LeftSix y₀ (fun y ↦ F (min s y) (θ y)))
    (h : ∀ s t, Used s t ∨ AtEnd s t → F s t = G s t) :
    LeftSix y₀ (fun y ↦ G (min s y) (θ y)) := by
  refine ContinuousWithinAt.congr_of_eventuallyEq f ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT y₀_pos] with y hy
    exact congrArg Eight.pack (h _ _ (.inl (used_curve pos hy))).symm
  · exact congrArg Eight.pack (h _ _ (.inr ⟨lt_min pos y₀_pos,min_le_right _ _,rfl⟩)).symm

private theorem left_θ : ContinuousWithinAt θ (Set.Iio y₀) y₀ := (left_point 0).snd

private theorem left_const (B : Six) : LeftSix y₀ (fun _ ↦ B) := continuousWithinAt_const

private theorem left_scaled {F : ℝ → Six} (f : LeftSix y₀ F) (c : ℝ) :
    LeftSix y₀ (fun y ↦ (F y).scale c) := f.scale continuousWithinAt_const

private theorem left_pure (pos : 0 < s) : LeftSix y₀ (fun y ↦ pureSix (min s y) (θ y)) :=
  left_congr (F := fun s t ↦ vecA s t (one .nil)) (G := pureSix) pos (left_vecA pos (one_forest .nil))
    fun _ _ h ↦ (small_forests h).2.1

private theorem left_leaf (pos : 0 < s) : LeftSix y₀ (fun y ↦ leafSix (min s y) (θ y)) :=
  left_congr (F := fun s t ↦ vecW s t (one Eight.leaf)) (G := leafSix) pos
    (left_vecW pos (one_forest Eight.leaf)) fun _ _ h ↦ (small_forests h).2.2.1

private theorem left_oneSix (pos : 0 < s) : LeftSix y₀ (fun y ↦ oneSix (min s y) (θ y)) :=
  left_congr (F := fun s t ↦ vecA s t (one Eight.leaf)) (G := oneSix) pos
    (left_vecA pos (one_forest Eight.leaf)) fun _ _ h ↦ (small_forests h).2.2.2.1

private theorem left_twig (pos : 0 < s) : LeftSix y₀ (fun y ↦ twigSix (min s y) (θ y)) :=
  left_congr (F := fun s t ↦ vecW s t (one Eight.twig)) (G := twigSix) pos
    (left_vecW pos (one_forest Eight.twig)) fun _ _ h ↦ (small_forests h).2.2.2.2.1

private theorem left_two (pos : 0 < s) : LeftSix y₀ (fun y ↦ twoSix (min s y) (θ y)) :=
  left_congr (F := fun s t ↦ vecW s t (one Eight.two)) (G := twoSix) pos
    (left_vecW pos (one_forest Eight.two)) fun _ _ h ↦ (small_forests h).2.2.2.2.2

private theorem left_vecZN (pos : 0 < s) (N : Forest → ℝ) :
    LeftSix y₀ (fun y ↦ vecZN (min s y) (θ y) N) := by
  simp only [vecZN]
  exact (((left_const _).plus (left_scaled (left_leaf pos) _)).plus
    (left_scaled (left_twig pos) _)).plus (left_scaled (left_two pos) _)

private theorem left_vecCN (pos : 0 < s) (N : Forest → ℝ) :
    LeftSix y₀ (fun y ↦ vecCN (min s y) (θ y) N) := by
  simp only [vecCN]
  exact ((left_pure pos).cat ((left_const _).plus (left_scaled (left_leaf pos) _))).plus
    (left_scaled (left_oneSix pos) _)

private theorem left_knownB (pos : 0 < s) (k : Option ℕ) (H' G' : Forest) :
    LeftSix y₀ (fun y ↦ knownB k H' G' (min s y) (θ y)) := by
  have a (G : Forest) := left_vecA pos (Xeq_bounded k G)
  have w := left_vecW pos (Xeq_bounded k (.node H' G'))
  have q {G : Forest} (hG : G ≠ .nil) := left_vecW pos (pricedGe_bounded hG)
  cases k with
  | some i =>
    have cut := Eight.left_sum (I := cuts (.node H' G')) (w := y₀)
      (V := fun y p ↦ (vecA (min s y) (θ y) (Neq p.2 i)).cat (vecW (min s y) (θ y) (pricedGe p.1)))
      fun p hp ↦ (a p.2).cat (q (mem_filter.mp hp).2)
    exact LeftSix.plus w (cut.scale left_θ)
  | none =>
    have cut := Eight.left_sum (I := (cuts (.node H' G')).erase (.node H' G',.nil)) (w := y₀)
      (V := fun y p ↦ (vecA (min s y) (θ y) (oneEq p.2)).cat (vecW (min s y) (θ y) (pricedGe p.1)))
      fun p hp ↦ (a p.2).cat (q (mem_filter.mp (mem_erase.mp hp).2).2)
    have last := Eight.left_sum (I := cuts (.node H' G')) (w := y₀)
      (V := fun y p ↦ (vecA (min s y) (θ y) (oneEq p.2)).cat (vecZN (min s y) (θ y) (oneGe p.1)))
      fun p _ ↦ (a p.2).cat (left_vecZN pos (oneGe p.1))
    have first := (a G').cat (left_vecZN pos (oneEq H'))
    exact (LeftSix.plus w (cut.scale left_θ)).plus
      (((left_vecA pos (one_forest .nil)).cat
        ((LeftSix.plus first last).plus (left_vecCN pos (oneGe (.node H' G'))))).scale (left_θ.pow 2))

end

/-! ### The equation (57) -/

section
variable {s t : ℝ}

/-- (57), (eq:transfer): let G = •H' G' be a nonempty forest, and let A' = A_{𝐗^≥_G} and W' = W_{𝐗^≥_G}. Then
W' = B_G + t A' ⊛ W^ϖ + ε t A_∅ ⊛ (𝗑 W' + t A' ⊛ Z),
with `knownB` for B_G. Here `none` stands for 𝟏^≥_G with ε = 1 and `some i` for N^≥_{G,i} with ε = 0. All sums in
this equation converge absolutely. -/
theorem eq_transfer (h : Used s t ∨ AtEnd s t) (k : Option ℕ) (H' G' : Forest) :
    ((∀ G, Converges s t (Xeq k G)) ∧ (∀ G, G ≠ .nil → Converges s t (Xge k G) ∧ Converges s t (pricedGe G)) ∧
      Converges s t ϖstar ∧ Converges s t (one .nil)) ∧
    vecW s t (Xge k (.node H' G')) =
      ((knownB k H' G' s t).plus (((vecA s t (Xge k (.node H' G'))).cat (vecW s t ϖstar)).scale t)).plus
        (((vecA s t (one .nil)).cat (((vecW s t (Xge k (.node H' G'))).scale priceX).plus
          (((vecA s t (Xge k (.node H' G'))).cat (vecZ s t)).scale t))).scale (switch k * t)) := by
  refine ⟨⟨fun G ↦ label_converges h (Xeq_bounded k G),fun G hG ↦
    ⟨label_converges h (Xge_bounded k hG),label_converges h (pricedGe_bounded hG)⟩,
    label_converges h star_bounded,label_converges h (one_forest .nil)⟩,?_⟩
  rcases h with h|⟨pos,le,rfl⟩
  · exact transfer_used h k H' G'
  have b := Xge_bounded k (G := .node H' G') fun e ↦ nomatch e
  have a := left_vecA pos b
  have w := left_vecW pos b
  have q := left_vecW pos star_bounded
  have p := left_vecA pos (one_forest .nil)
  exact end_vector (fun s t ↦ vecW s t (Xge k (.node H' G')))
    (fun s t ↦ ((knownB k H' G' s t).plus
      (((vecA s t (Xge k (.node H' G'))).cat (vecW s t ϖstar)).scale t)).plus
        (((vecA s t (one .nil)).cat (((vecW s t (Xge k (.node H' G'))).scale priceX).plus
          (((vecA s t (Xge k (.node H' G'))).cat (vecZ s t)).scale t))).scale (switch k * t))) pos le w
    (((left_knownB pos k H' G').plus ((a.cat q).scale left_θ)).plus
      ((p.cat ((w.scale continuousWithinAt_const).plus ((a.cat (left_small s).1).scale left_θ))).scale
        (continuousWithinAt_const.mul left_θ)))
    fun _ _ u ↦ transfer_used u k H' G'

/-! ### The equations A(M) = W(M) + A(RM) -/

/-- The right sides of the equations A(M) = W(M) + A(RM). The third coordinate is the given one. -/
private def redStep (t : ℝ) (A W : Six) : Six :=
  ⟨W.empty,W.single + t*W.empty,A.val,W.l + t*A.val,W.tree + t*Eight.chosen.y*A.l,W.ll + t*A.l⟩

private theorem step_used (h : Used s t) {X : Forest → ℝ} (hX : RootBounded X) :
    vecA s t X = redStep t (vecA s t X) (vecW s t X) := by
  rw [used_vecA h hX.grows.linear,used_vecW h hX.grows.linear]
  obtain ⟨T,V,w,x,reg,hx,pos,le,_,e,_⟩ := used_regular h
  have r := reg.red hX.grows.linear hx pos le
  rw [e] at r
  rw [redStep,← r.single,← r.empty,← r.last,← r.tree,← r.two]

private theorem step_eq (h : Used s t ∨ AtEnd s t) {X : Forest → ℝ} (hX : RootBounded X) :
    vecA s t X = redStep t (vecA s t X) (vecW s t X) := by
  rcases h with h|⟨pos,le,rfl⟩
  · exact step_used h hX
  have c : Continuous (fun z : ℝ × (Eight.Packed × Eight.Packed) ↦
      Eight.pack (redStep z.1 (Eight.unpack z.2.1) (Eight.unpack z.2.2))) := by
    dsimp only [redStep,Eight.pack,Eight.unpack]
    fun_prop
  have a := left_vecA pos hX
  have w := left_vecW pos hX
  have g : LeftSix y₀ (fun y ↦ redStep (θ y) (vecA (min s y) (θ y) X) (vecW (min s y) (θ y) X)) :=
    c.continuousAt.comp_continuousWithinAt
      (ContinuousWithinAt.prodMk left_θ (ContinuousWithinAt.prodMk a w))
  exact end_vector (fun s t ↦ vecA s t X) (fun s t ↦ redStep t (vecA s t X) (vecW s t X)) pos le a g
    fun _ _ u ↦ step_used u hX

private theorem red_all (h : Used s t ∨ AtEnd s t) {X : Forest → ℝ} (hX : RootBounded X) :
    (hₛ s t - kₛ s t) * A t X (mₛ s) = jₛ s t (vecW s t X) - kₛ s t * A t X (fun _ ↦ 1) :=
  (eq_red (h.imp (fun u ↦ ⟨u,hX.grows⟩) fun e ↦ ⟨e,hX⟩)).2.2

/-- The points (s,t) have 0 < s ≤ 1 and 0 < t ≤ 1/5. -/
private theorem region (h : Used s t ∨ AtEnd s t) : 0 < s ∧ s ≤ 1 ∧ 0 < t ∧ t ≤ 1/5 := by
  rcases h with h|⟨pos,le,rfl⟩
  · obtain ⟨T,V,w,x,reg,hx,pos,le,sm,e,up⟩ := used_regular h
    refine ⟨pos,sm,?_,up.le⟩
    rcases h with ⟨_,ht⟩|⟨y,hy,hs,hsy,e⟩
    · exact ht.1
    · rw [e]
      exact θ_pos ⟨hs.trans_le hsy,hy.le⟩
  · exact ⟨pos,le.trans turn.small,τ_pos,turn.upper⟩

private theorem red_law (h : Used s t ∨ AtEnd s t) {X : Forest → ℝ} (hX : RootBounded X) :
    Eight.RedLaw s t (vecA s t X) (vecW s t X) (A t X (fun _ ↦ 1)) := by
  have e := step_eq h hX
  have v := red_all h hX
  rw [hₛ_eq,jₛ_eq,kₛ_eq s t (region h).1.ne'] at v
  have a := congrArg Six.empty e
  have b := congrArg Six.single e
  have c := congrArg Six.l e
  have d := congrArg Six.tree e
  have f := congrArg Six.ll e
  exact ⟨a,b,c,d,f,v⟩

/-! ### The solution of (57) and the equation (58) -/

/-- The coefficients t, t W^ϖ, ε t A_∅ and t Z of (57). They do not depend on the label. The function `solve`
of the library solves (57) for W' when B_G and the coordinate A'(m_s) are given, in the order of the
coordinates 𝟏_{U=∅}, 𝟏_{U=•}, m_s, S₁, S₂, S₃. -/
def labelBlock (ε s t : ℝ) : Eight.Block :=
  ⟨t,(vecW s t ϖstar).scale t,(vecA s t (one .nil)).scale (ε*t),(vecZ s t).scale t⟩

/-- The divisor 𝖽_ε(s). The last term is 𝗃_s(W') for the solution with B_G = 0 and A'(m_s) = 1. -/
def labelDivisor (ε s t : ℝ) : ℝ := hₛ s t - kₛ s t - jₛ s t ((labelBlock ε s t).solve zeroSix 1)

/-- The number 𝖻_G(s) as a function of the vector B_G. It is 𝗃_s(W') for the solution with A'(m_s) = 0. -/
def labelSource (ε s t : ℝ) (B : Six) : ℝ := jₛ s t ((labelBlock ε s t).solve B 0)

/-- Nothing is divided by zero in `solve`. -/
theorem label_pivots (h : Used s t ∨ AtEnd s t) (k : Option ℕ) : (labelBlock (switch k) s t).Pivots := by
  obtain ⟨pos,sm,ht,hi⟩ := region h
  have p := LabelDivisors.block_positive ⟨pos.le,sm⟩ ht.le hi 0 k
  have q := LabelDivisors.total_eq s 0 ht.le hi
  have w : (vecW s t ϖstar).empty = LabelDivisors.wEmpty t := (red_law h star_bounded).empty.symm
  have r : (labelBlock (switch k) s t).R = (Eight.frozenBlock k (s,t,0)).R := by
    change (vecA s t (one .nil)).scale (switch k * t) = Eight.feedbackBlock k s t
    rw [feedback_eq,(small_forests h).2.1]
  have den (e : ℝ) : (labelBlock (switch k) s t).den e = (Eight.frozenBlock k (s,t,0)).den e := by
    change 1 - t*(vecW s t ϖstar).empty - e*(Eight.chosen.x + t*(vecZ s t).empty) =
      1 - t*(Eight.fullQ (s,t,0)).empty - e*(Eight.chosen.x + t*(Eight.lastSix s t).empty)
    rw [w,vecZ_eq]
    linear_combination -q
  refine ⟨?_,?_,?_⟩
  · rw [den,r]
    exact p.1.ne'
  · rw [Eight.Block.valDen,r]
    exact p.2.1.ne'
  · rw [den,r]
    exact p.2.2.ne'

section
variable (m : Eight.Block) (c : ℝ) (B C : Six)

private theorem empty_add : m.empty ((B.scale c).plus C) = c * m.empty B + m.empty C := by
  simp only [Eight.Block.empty,Six.scale,Six.plus]
  ring

private theorem ke_add : m.ke ((B.scale c).plus C) = c * m.ke B + m.ke C := by
  simp only [Eight.Block.ke,empty_add]
  ring

private theorem single_add : m.single ((B.scale c).plus C) = c * m.single B + m.single C := by
  simp only [Eight.Block.single,empty_add,ke_add]
  simp only [Six.scale,Six.plus]
  ring

private theorem kj_add : m.kj ((B.scale c).plus C) = c * m.kj B + m.kj C := by
  simp only [Eight.Block.kj,empty_add,single_add]
  ring

private theorem val_add : m.valPart ((B.scale c).plus C) 0 = c * m.valPart B 0 + m.valPart C 0 := by
  simp only [Eight.Block.valPart,Six.scale,Six.plus]
  ring

private theorem last_add : m.lastPart ((B.scale c).plus C) 0 = c * m.lastPart B 0 + m.lastPart C 0 := by
  simp only [Eight.Block.lastPart,ke_add]
  simp only [Six.scale,Six.plus]
  ring

private theorem tree_add : m.treePart ((B.scale c).plus C) 0 = c * m.treePart B 0 + m.treePart C 0 := by
  simp only [Eight.Block.treePart,ke_add,last_add]
  simp only [Six.scale,Six.plus]
  ring

private theorem two_add : m.twoPart ((B.scale c).plus C) 0 = c * m.twoPart B 0 + m.twoPart C 0 := by
  simp only [Eight.Block.twoPart,ke_add,kj_add,last_add]
  simp only [Six.scale,Six.plus]
  ring

end

/-- 𝖻_G depends linearly on B_G. -/
theorem source_linear (ε s t c : ℝ) (B C : Six) :
    labelSource ε s t ((B.scale c).plus C) = c * labelSource ε s t B + labelSource ε s t C := by
  simp only [labelSource,jₛ,Eight.Block.solve,val_add,last_add,tree_add,two_add]
  ring

/-- (58), (eq:divisor): 𝖽_ε(s) A'(m_s) = 𝖻_G(s) - 𝗄_s A'(1), where 𝖻_G(s) is the linear function `labelSource` of B_G,
and the divisor 𝖽_ε(s) depends only on ε, s and t, not on the label. Here A' = A_{𝐗^≥_G} for G = •H' G'. The sums
A'(m_s) and A'(1) converge absolutely. -/
theorem eq_divisor (h : Used s t ∨ AtEnd s t) (k : Option ℕ) (H' G' : Forest) :
    Converges s t (Xge k (.node H' G')) ∧
    Summable (fun p ↦ |pairTerm t (Xge k (.node H' G')) (fun _ ↦ 1) p|) ∧
    (∀ (c : ℝ) (B C : Six), labelSource (switch k) s t ((B.scale c).plus C) =
      c * labelSource (switch k) s t B + labelSource (switch k) s t C) ∧
    labelDivisor (switch k) s t * A t (Xge k (.node H' G')) (mₛ s) =
      labelSource (switch k) s t (knownB k H' G' s t) -
        kₛ s t * A t (Xge k (.node H' G')) (fun _ ↦ 1) := by
  have b := Xge_bounded k (G := .node H' G') fun e ↦ nomatch e
  have conv := label_converges h b
  have pos := (region h).1
  refine ⟨conv,converges_one pos.le conv,source_linear _ s t,?_⟩
  have e := (eq_transfer h k H' G').2
  rw [priceX_eq,← same_transfer] at e
  have r := (labelBlock (switch k) s t).residual (label_pivots h k) (red_law h b) e
  rw [labelDivisor,labelSource,hₛ_eq,kₛ_eq s t pos.ne',jₛ_eq,jₛ_eq]
  exact r.symm

end

/-- info: 'PaperLower.knownB_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms knownB_eq
/-- info: 'PaperLower.eq_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_transfer
/-- info: 'PaperLower.eq_divisor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_divisor

end
end PaperLower
