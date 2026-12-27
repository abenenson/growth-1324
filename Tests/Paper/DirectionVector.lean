import Tests.Paper.EquationRange
import Tests.Paper.RateEvents

/-! # Appendix D.3, the vector P in formulas

The function `θ` and the number `y₀` are those of `lemma22_curve`. The last theorem says that P is
the vector from which the slope test starts. -/
namespace PaperLower
open Domino Domino.Motif Domino.Motif.Bind Domino.Checker.Direct.Cuts
open Domino.Motif.Eight (Six LinearWeight unitSix pureSix oneSix leafSix twigSix twoSix)
open Set
noncomputable section

/-! ### The contribution of a vertex -/

/-- ϖ*(T) = ϖ(T*), Section 5.4. -/
def ϖstar (T : Forest) : ℝ := ϖ T.mirror

/-- ι(H) = c - log ϖ*(H) + κ*(H), Appendix D.3. -/
def ι (c : ℝ) (H : Forest) : ℝ := c - Real.log (ϖstar H) + κstar H

/-- 𝗇₁, Appendix D.3. -/
def n₁ (c : ℝ) : ℝ := 2*c - Real.log 0.7651
/-- 𝗇₂, Appendix D.3. -/
def n₂ (c : ℝ) : ℝ := n₁ c + c - Real.log 0.7489
/-- 𝗇₃, Appendix D.3. It contains the rate r⁼_{•,0}. -/
def n₃ (c : ℝ) : ℝ := 3*c - Real.log 0.6224 + Real.log (rEq Eight.leaf 0 / β)

theorem star_eq : ϖstar = Eight.chosen.blue := funext fun T ↦ ϖ_eq T.mirror

private theorem price_y : Eight.chosen.y = 0.7651 := by
  norm_num [Eight.Weights.y,Eight.chosen]
private theorem price_c : Eight.chosen.c = 0.7489 := by
  norm_num [Eight.Weights.c,Eight.chosen]
private theorem price_d : Eight.chosen.d = 0.6224 := by
  norm_num [Eight.Weights.d,Eight.chosen]

/-- The library's name for log(r⁼_{•,0}/β). -/
private theorem leaf_rate : law.bonus Eight.leaf 0 = Real.log (rEq Eight.leaf 0 / β) := by
  have l : firstLabel Eight.leaf = Eight.leaf :=
    Rule.Real.menu.exact_label Rule.Real.menu.singleton
  have r : rateAfter Eight.leaf 0 = rEq Eight.leaf 0 := by
    rw [rateAfter,l,ite_eq_left rfl]
  rw [← r,rateAfter_eq,β,Real.log_div (law.actual_pos _ _).ne' law.positive.ne']
  rfl

/-- μ*(H) + ι(H) is the statistic of the single tree •H. -/
private theorem one_tree (c : ℝ) (H : Forest) :
    μ c H.mirror + ι c H = Eight.mark law c (.node H .nil) := by
  have e : Eight.mark law c (.node H .nil) = Eight.toll law c H + Eight.mark law c H + 0 := rfl
  rw [e,μ_mirror,ι,star_eq,κstar,rootSum_mirror,Eight.toll]
  ring

/-- μ*(T' •H) = μ*(T') + μ*(H) + ι(H). -/
theorem statistic_append (c : ℝ) (T' H : Forest) :
    μ c (T'.join (.node H .nil)).mirror = μ c T'.mirror + μ c H.mirror + ι c H := by
  have e := Eight.mark_append law c T' H
  rw [add_assoc,one_tree,μ_mirror,μ_mirror]
  exact e

/-- The numbers μ*(H) + ι(H) for H = ∅, •, •(•), ••. -/
theorem small_contributions (c : ℝ) :
    μ c (Forest.mirror .nil) + ι c .nil = c ∧
    μ c Eight.leaf.mirror + ι c Eight.leaf = n₁ c ∧
    μ c Eight.twig.mirror + ι c Eight.twig = n₂ c ∧
    μ c Eight.two.mirror + ι c Eight.two = n₃ c := by
  simp only [one_tree]
  refine ⟨Eight.mark_leaf law c,?_,?_,?_⟩
  · exact (Eight.mark_twig law c).trans (by rw [price_y,n₁])
  · refine (Eight.mark_path law c).trans ?_
    rw [price_y,price_c,n₂,n₁]
    ring
  · refine (Eight.mark_cherry law c).trans ?_
    rw [price_d,leaf_rate,n₃]

/-- The numbers μ*(T) for the special lists T = •, •(•), ••. -/
theorem special_statistics (c : ℝ) :
    μ c Eight.leaf.mirror = c ∧ μ c Eight.twig.mirror = n₁ c ∧ μ c Eight.two.mirror = 2*c := by
  simp only [μ_mirror]
  exact ⟨Eight.mark_leaf law c,(Eight.mark_twig law c).trans (by rw [price_y,n₁]),
    Eight.mark_two law c⟩

/-! ### The vectors -/

/-- 𝗅(v) = v log v, Appendix D.3. -/
def ℓ (v : ℝ) : ℝ := v * Real.log v

/-- The difference of two vectors. -/
def minus (A B : Six) : Six :=
  ⟨A.empty - B.empty,A.single - B.single,A.val - B.val,A.l - B.l,A.tree - B.tree,A.ll - B.ll⟩

/-- The vector Z', Appendix D.3. -/
def vecZ' (c s t : ℝ) : Six :=
  (((unitSix.scale ((0.5161 - priceX) * c)).plus
    ((leafSix s t).scale ((0.5684 - priceX) * 0.7651 * n₁ c))).plus
    ((twigSix s t).scale ((0.6471 - priceX) * 0.7489 * n₂ c))).plus
    ((twoSix s t).scale ((0.6539 - priceX) * 0.6224 * n₃ c))

/-- The vector C', Appendix D.3. -/
def vecC' (c s t : ℝ) : Six :=
  ((pureSix s t).cat ((unitSix.scale (0.2490 * c)).plus
    ((leafSix s t).scale (0.1805 * 0.7651 * n₁ c)))).plus
    ((oneSix s t).scale (0.1063 * (2*c)))

/-- The vector Z'', Appendix D.3. -/
def vecZ'' (s t : ℝ) : Six :=
  (((unitSix.scale (ℓ 0.5161 - ℓ priceX)).plus
    ((leafSix s t).scale ((ℓ 0.5684 - ℓ priceX) * 0.7651))).plus
    ((twigSix s t).scale ((ℓ 0.6471 - ℓ priceX) * 0.7489))).plus
    ((twoSix s t).scale ((ℓ 0.6539 - ℓ priceX) * 0.6224))

/-- The vector C'', Appendix D.3. -/
def vecC'' (s t : ℝ) : Six :=
  ((pureSix s t).cat ((unitSix.scale (ℓ 0.7651 - ℓ 0.5161)).plus
    ((leafSix s t).scale ((ℓ 0.7489 - ℓ 0.5684) * 0.7651)))).plus
    ((oneSix s t).scale (ℓ 0.6224 - ℓ 0.5161))

/-- P = W_{ϖ*ι} + t(A ⊛ Z' + C'), the line after (54), (eq:dot). -/
def P (c s t : ℝ) : Six :=
  (vecW s t (fun T ↦ ϖstar T * ι c T)).plus
    ((((vecA s t (fun _ ↦ 1)).cat (vecZ' c s t)).plus (vecC' c s t)).scale t)

/-- P^ex = c W^ϖ + t(A ⊛ (Z' - Z'' - 𝗅(𝗑) W^ϖ) + C' - C''), Appendix D.3. -/
def Pex (c s t : ℝ) : Six :=
  ((vecW s t ϖstar).scale c).plus
    ((((vecA s t (fun _ ↦ 1)).cat
      (minus (minus (vecZ' c s t) (vecZ'' s t)) ((vecW s t ϖstar).scale (ℓ priceX)))).plus
      (minus (vecC' c s t) (vecC'' s t))).scale t)

private theorem plus_comm (A B : Six) : A.plus B = B.plus A := by
  simp only [Six.plus,add_comm]

/-! ### The functions of T grow at most linearly -/

private theorem weight_star : LinearWeight ϖstar := by
  rw [star_eq]
  exact Eight.weight_blue

private theorem weight_log : LinearWeight (fun T ↦ ℓ (Eight.chosen.blue T)) := by
  refine ⟨1,zero_le_one,fun p ↦ ?_⟩
  have b : |ℓ (Eight.chosen.blue p.1)| < 1 := by
    rw [ℓ,mul_comm]
    exact Real.abs_log_mul_self_lt _ (Eight.positive _) (Eight.price_range _).2
  rw [one_mul]
  exact b.le.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))

/-- ϖ*κ* is the library's cost of the earlier siblings. -/
theorem sibling_eq : (fun T ↦ ϖstar T * κstar T) = Eight.siblingCost law := by
  funext T
  rw [star_eq,κstar,rootSum_mirror]
  rfl

private theorem weight_sibling : LinearWeight (fun T ↦ ϖstar T * κstar T) := by
  rw [sibling_eq]
  exact Eight.sibling_bound law

private theorem weight_sum {F G H : Forest → ℝ} (c : ℝ) (hF : LinearWeight F)
    (hG : LinearWeight G) (hH : LinearWeight H) :
    LinearWeight (fun T ↦ c * F T - G T + H T) := by
  obtain ⟨K,hK,f⟩ := hF
  obtain ⟨L,hL,g⟩ := hG
  obtain ⟨M,hM,h⟩ := hH
  refine ⟨|c| * K + L + M,by positivity,fun p ↦ ?_⟩
  have e : |c * F p.1| ≤ |c| * (K * (Motif.size p + 1 : ℝ)) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (f p) (abs_nonneg c)
  change |c * F p.1 - G p.1 + H p.1| ≤ _
  obtain ⟨a₁,a₂⟩ := abs_le.mp e
  obtain ⟨b₁,b₂⟩ := abs_le.mp (g p)
  obtain ⟨d₁,d₂⟩ := abs_le.mp (h p)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem parts (c : ℝ) : (fun T ↦ ϖstar T * ι c T) =
    fun T ↦ c * ϖstar T - ℓ (Eight.chosen.blue T) + ϖstar T * κstar T := by
  funext T
  rw [ι,ℓ,← star_eq]
  ring

private theorem weight_ι (c : ℝ) : LinearWeight (fun T ↦ ϖstar T * ι c T) := by
  rw [parts]
  exact weight_sum c weight_star weight_log weight_sibling

/-! ### The equation for the function 𝗅 of the price -/

/-- The differences of values of 𝗅 in Z'' and C''. -/
private def logs : Eight.Weights where
  x := ℓ priceX
  j := ℓ 0.5161 - ℓ priceX
  a := ℓ 0.7651 - ℓ 0.5161
  e := ℓ 0.5684 - ℓ priceX
  h := ℓ 0.6471 - ℓ priceX
  b := ℓ 0.6539 - ℓ priceX
  i := ℓ 0.7489 - ℓ 0.5684
  o := ℓ 0.6224 - ℓ 0.5161

private theorem last_values (H : Forest) :
    (one .nil H = 1 ∧ one Eight.leaf H = 0 ∧ one Eight.twig H = 0 ∧ one Eight.two H = 0) ∨
    (one .nil H = 0 ∧ one Eight.leaf H = 1 ∧ one Eight.twig H = 0 ∧ one Eight.two H = 0) ∨
    (one .nil H = 0 ∧ one Eight.leaf H = 0 ∧ one Eight.twig H = 1 ∧ one Eight.two H = 0) ∨
    (one .nil H = 0 ∧ one Eight.leaf H = 0 ∧ one Eight.twig H = 0 ∧ one Eight.two H = 1) ∨
    (one .nil H = 0 ∧ one Eight.leaf H = 0 ∧ one Eight.twig H = 0 ∧ one Eight.two H = 0) := by
  by_cases a : H = .nil
  · subst a
    exact .inl ⟨one_self _,one_ne (by decide),one_ne (by decide),one_ne (by decide)⟩
  by_cases b : H = Eight.leaf
  · subst b
    exact .inr (.inl ⟨one_ne a,one_self _,one_ne (by decide),one_ne (by decide)⟩)
  by_cases d : H = Eight.twig
  · subst d
    exact .inr (.inr (.inl ⟨one_ne a,one_ne b,one_self _,one_ne (by decide)⟩))
  by_cases e : H = Eight.two
  · subst e
    exact .inr (.inr (.inr (.inl ⟨one_ne a,one_ne b,one_ne d,one_self _⟩)))
  exact .inr (.inr (.inr (.inr ⟨one_ne a,one_ne b,one_ne d,one_ne e⟩)))

private theorem first_values (T' : Forest) :
    (one .nil T' = 1 ∧ one Eight.leaf T' = 0) ∨ (one .nil T' = 0 ∧ one Eight.leaf T' = 1) ∨
    (one .nil T' = 0 ∧ one Eight.leaf T' = 0) := by
  by_cases a : T' = .nil
  · subst a
    exact .inl ⟨one_self _,one_ne (by decide)⟩
  by_cases b : T' = Eight.leaf
  · subst b
    exact .inr (.inl ⟨one_ne a,one_self _⟩)
  exact .inr (.inr ⟨one_ne a,one_ne b⟩)

private theorem sum_j : Eight.chosen.x + Eight.chosen.j = 0.5161 := by norm_num [Eight.chosen]
private theorem sum_e : Eight.chosen.x + Eight.chosen.e = 0.5684 := by norm_num [Eight.chosen]
private theorem sum_h : Eight.chosen.x + Eight.chosen.h = 0.6471 := by norm_num [Eight.chosen]
private theorem sum_b : Eight.chosen.x + Eight.chosen.b = 0.6539 := by norm_num [Eight.chosen]
private theorem sum_a : 0.5161 + Eight.chosen.a = 0.7651 := by norm_num [Eight.chosen]
private theorem sum_o : 0.5161 + Eight.chosen.o = 0.6224 := by norm_num [Eight.chosen]
private theorem sum_i : 0.5684 + Eight.chosen.i = 0.7489 := by norm_num [Eight.chosen]

/-- 𝗅(ϖ*(T' •H)) as a constant, a term for H and a term for the whole list. -/
private theorem log_split (T' H : Forest) :
    ℓ (Eight.chosen.blue (Eight.grow T' H)) =
      ℓ priceX + Eight.lastCost logs H + Eight.wholeCost logs T' H := by
  rw [Eight.price_parts]
  change ℓ (Eight.chosen.x +
      (Eight.chosen.j * one .nil H + Eight.chosen.e * one Eight.leaf H +
        Eight.chosen.h * one Eight.twig H + Eight.chosen.b * one Eight.two H) +
      (one .nil T' * (Eight.chosen.a * one .nil H + Eight.chosen.i * one Eight.leaf H) +
        one Eight.leaf T' * (Eight.chosen.o * one .nil H))) =
    ℓ priceX + ((ℓ 0.5161 - ℓ priceX) * one .nil H + (ℓ 0.5684 - ℓ priceX) * one Eight.leaf H +
        (ℓ 0.6471 - ℓ priceX) * one Eight.twig H + (ℓ 0.6539 - ℓ priceX) * one Eight.two H) +
      (one .nil T' * ((ℓ 0.7651 - ℓ 0.5161) * one .nil H +
        (ℓ 0.7489 - ℓ 0.5684) * one Eight.leaf H) +
        one Eight.leaf T' * ((ℓ 0.6224 - ℓ 0.5161) * one .nil H))
  rw [priceX_eq]
  rcases last_values H with ⟨p,q,r,u⟩|⟨p,q,r,u⟩|⟨p,q,r,u⟩|⟨p,q,r,u⟩|⟨p,q,r,u⟩ <;>
    rcases first_values T' with ⟨v,w⟩|⟨v,w⟩|⟨v,w⟩ <;>
    simp only [p,q,r,u,v,w,mul_one,mul_zero,one_mul,zero_mul,add_zero,zero_add,
      sum_j,sum_e,sum_h,sum_b,sum_a,sum_o,sum_i] <;>
    ring

private theorem price_test (F H : Forest) (z : ℝ) :
    Eight.chosen.blue H * (z * one F H) = z * Eight.chosen.blue F * one F H := by
  by_cases h : H = F
  · rw [h]
    ring
  · rw [one_ne h]
    ring

private theorem log_join :
    Eight.fromList (fun T ↦ ℓ (Eight.chosen.blue T)) =
      Eight.outer (fun _ ↦ 1) (ℓ priceX • Eight.chosen.blue + Eight.lastObs logs) +
        Eight.wholeObs logs := by
  funext T' H
  have b : Eight.chosen.blue .nil = 1 := rfl
  have o (z : ℝ) := price_test .nil H z
  have l (z : ℝ) := price_test Eight.leaf H z
  have p (z : ℝ) := price_test Eight.twig H z
  have q (z : ℝ) := price_test Eight.two H z
  rw [b] at o
  rw [Eight.price_leaf] at l
  rw [Eight.price_twig] at p
  rw [Eight.price_two] at q
  change Eight.chosen.blue H * ℓ (Eight.chosen.blue (Eight.grow T' H)) =
    1 * (ℓ priceX * Eight.chosen.blue H +
      (logs.j * one .nil H + logs.e * Eight.chosen.y * one Eight.leaf H +
        logs.h * Eight.chosen.c * one Eight.twig H + logs.b * Eight.chosen.d * one Eight.two H)) +
      (one .nil T' * (logs.a * one .nil H + logs.i * Eight.chosen.y * one Eight.leaf H) +
        one Eight.leaf T' * (logs.o * one .nil H))
  rw [log_split]
  change Eight.chosen.blue H * (ℓ priceX +
      (logs.j * one .nil H + logs.e * one Eight.leaf H +
        logs.h * one Eight.twig H + logs.b * one Eight.two H) +
      (one .nil T' * (logs.a * one .nil H + logs.i * one Eight.leaf H) +
        one Eight.leaf T' * (logs.o * one .nil H))) = _
  linear_combination o logs.j + l logs.e + p logs.h + q logs.b +
    one .nil T' * (o logs.a + l logs.i) + one Eight.leaf T' * o logs.o

section
variable {Θ V : ℝ → ℝ} {w x s : ℝ}

/-- The derivation of (52), (eq:child), with 𝗅(ϖ*) in place of ϖ*, which gives the vector
W_{𝗅(ϖ*)} = t(A ⊛ (𝗅(𝗑) W^ϖ + Z'') + C''). -/
private theorem log_vector (h : Eight.Regular Θ V w) (hx : x ∈ Ioo 0 w) (hs : 0 < s)
    (le : s ≤ x) (sm : s ≤ 1) (hu : Θ x < 1/5) :
    Eight.six Eight.blueCount (fun T ↦ ℓ (Eight.chosen.blue T)) s (Θ x) =
      ((((Eight.six Eight.allCount (fun _ ↦ 1) s (Θ x)).cat
        (((Eight.six Eight.blueCount Eight.chosen.blue s (Θ x)).scale (ℓ priceX)).plus
          (vecZ'' s (Θ x)))).plus (vecC'' s (Θ x))).withStart 0 (Θ x)) := by
  obtain ⟨a,b,c,d,e⟩ := h.small_shapes hx hs le sm hu
  have r (G : Forest → ℝ) (hg : LinearWeight G) (F : Forest) :=
    h.product hx hs.le le hg (Eight.weight_iso F)
  have p := h.product hx hs.le le Eight.weight_one Eight.weight_blue
  have j := r _ Eight.weight_one .nil
  have l := r _ Eight.weight_one Eight.leaf
  have m := r _ Eight.weight_one Eight.twig
  have o := r _ Eight.weight_one Eight.two
  rw [Eight.blank_six] at j
  rw [b] at l
  rw [d] at m
  rw [e] at o
  have z := (((j.right_scale logs.j).right_add
    (l.right_scale (logs.e*Eight.chosen.y))).right_add
    (m.right_scale (logs.h*Eight.chosen.c))).right_add (o.right_scale (logs.b*Eight.chosen.d))
  have f := r _ (Eight.weight_iso .nil) .nil
  have g := r _ (Eight.weight_iso .nil) Eight.leaf
  have i := r _ (Eight.weight_iso Eight.leaf) .nil
  rw [a,Eight.blank_six] at f
  rw [a,b] at g
  rw [c,Eight.blank_six] at i
  have v := ((f.right_scale logs.a).right_add (g.right_scale (logs.i*Eight.chosen.y))).add
    (i.right_scale logs.o)
  have w : Eight.JoinedSix s (Θ x)
      (Eight.outer (fun _ ↦ 1) (ℓ priceX • Eight.chosen.blue + Eight.lastObs logs) +
        Eight.wholeObs logs) _ := ((p.right_scale (ℓ priceX)).right_add z).add v
  rw [← log_join] at w
  have zero : ℓ (Eight.chosen.blue .nil) = 0 := by
    rw [show Eight.chosen.blue .nil = 1 from rfl,ℓ,Real.log_one,mul_zero]
  have q : Eight.six Eight.blueCount (fun T ↦ ℓ (Eight.chosen.blue T)) s (Θ x) =
      Six.withStart (ℓ (Eight.chosen.blue .nil)) (Θ x) _ := Eight.JoinedSix.finish w
  rw [zero,price_y,price_c,price_d,cat_scaled (oneSix s (Θ x))] at q
  exact q

private theorem combination {F G H : Forest → ℝ} (c : ℝ) (reg : Eight.Regular Θ V w)
    (hx : x ∈ Ioo 0 w) (hs : 0 < s) (le : s ≤ x) (hF : LinearWeight F)
    (hG : LinearWeight G) (hH : LinearWeight H) :
    Eight.six Eight.blueCount (fun T ↦ c * F T - G T + H T) s (Θ x) =
      (minus ((Eight.six Eight.blueCount F s (Θ x)).scale c)
        (Eight.six Eight.blueCount G s (Θ x))).plus (Eight.six Eight.blueCount H s (Θ x)) := by
  have k (M : Forest → ℝ) (hM : ∀ U, |M U| ≤ Eight.chosen.marker x U) :
      Eight.total Eight.blueCount (fun T ↦ c * F T - G T + H T) (Θ x) M =
        c * Eight.total Eight.blueCount F (Θ x) M - Eight.total Eight.blueCount G (Θ x) M +
          Eight.total Eight.blueCount H (Θ x) M := by
    have f := reg.raw_sum hx Eight.blue_sub hF hM
    have g := reg.raw_sum hx Eight.blue_sub hG hM
    have h := reg.raw_sum hx Eight.blue_sub hH hM
    apply Eight.total_of_raw
    apply (((f.mul_left c).sub g).add h).congr_fun
    intro p
    simp only [Eight.weighed]
    ring
  have o (L : Forest) := k _ (Eight.small_iso (hs.le.trans le) L)
  have m := k _ (Eight.small_marker hs.le le)
  have r (L : Forest) := k _ (Eight.small_strip hs.le le L)
  simp only [Eight.six,Eight.Weights.initial,minus,Six.scale,Six.plus,Six.mk.injEq]
  exact ⟨o _,o _,m,r _,r _,r _⟩

end

/-! ### The formula for P -/

private theorem rearrange (c l t : ℝ) (A Q K Z₁ Z₂ C₁ C₂ : Six) :
    ((minus (Q.scale c) (((A.cat ((Q.scale l).plus Z₂)).plus C₂).withStart 0 t)).plus K).plus
      (((A.cat Z₁).plus C₁).scale t) =
    ((Q.scale c).plus
      (((A.cat (minus (minus Z₁ Z₂) (Q.scale l))).plus (minus C₁ C₂)).scale t)).plus K := by
  simp only [minus,Six.scale,Six.plus,Six.cat,Six.withStart,Six.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring

/-- The formula P = P^ex + W_{ϖ*κ*} for the points (s,t) before the end of the curve. All sums in it
converge. -/
theorem P_formula (c : ℝ) {s t : ℝ} (h : Used s t) :
    (∀ X ∈ ([fun _ ↦ 1,ϖstar,fun T ↦ ϖstar T * ι c T,fun T ↦ ϖstar T * κstar T] :
      List (Forest → ℝ)), ∀ M ∈ observables s,
        Summable (pairTerm t X M) ∧ Summable (lastTerm t X M)) ∧
    P c s t = (Pex c s t).plus (vecW s t (fun T ↦ ϖstar T * κstar T)) := by
  constructor
  · intro X hX M hM
    have bound := observable_le (used_pos h).le le_rfl hM
    have linear : LinearWeight X := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hX
      rcases hX with rfl|rfl|rfl|rfl
      · exact Eight.weight_one
      · exact weight_star
      · exact weight_ι c
      · exact weight_sibling
    exact ⟨(used_sum_A h linear bound).summable,(used_sum_W h linear bound).summable⟩
  obtain ⟨Θ,V,w,x,reg,hx,hs,le,sm,e',hu⟩ := used_regular h
  subst e'
  have e : vecW s (Θ x) (fun T ↦ ϖstar T * ι c T) =
      (minus ((vecW s (Θ x) ϖstar).scale c)
        (Eight.six Eight.blueCount (fun T ↦ ℓ (Eight.chosen.blue T)) s (Θ x))).plus
        (vecW s (Θ x) (fun T ↦ ϖstar T * κstar T)) := by
    rw [used_vecW h (weight_ι c),used_vecW h weight_star,used_vecW h weight_sibling,parts c]
    exact combination c reg hx hs le weight_star weight_log weight_sibling
  have l := log_vector reg hx hs le sm hu
  rw [← used_vecA h Eight.weight_one,← star_eq,← used_vecW h weight_star] at l
  rw [star_eq] at l
  rw [P,Pex,e,star_eq,l]
  exact rearrange _ _ _ _ _ _ _ _ _ _

/-! ### P and the slope test -/

private theorem supplements_eq (c : ℝ) : Eight.supplements law c =
    { x := c * priceX - ℓ priceX
      j := c * (0.5161 - priceX) + ((0.5161 - priceX) * c - (ℓ 0.5161 - ℓ priceX))
      a := c * 0.2490 + (0.2490 * c - (ℓ 0.7651 - ℓ 0.5161))
      e := c * (0.5684 - priceX) + ((0.5684 - priceX) * n₁ c - (ℓ 0.5684 - ℓ priceX))
      h := c * (0.6471 - priceX) + ((0.6471 - priceX) * n₂ c - (ℓ 0.6471 - ℓ priceX))
      b := c * (0.6539 - priceX) + ((0.6539 - priceX) * n₃ c - (ℓ 0.6539 - ℓ priceX))
      i := c * 0.1805 + (0.1805 * n₁ c - (ℓ 0.7489 - ℓ 0.5684))
      o := c * 0.1063 + (0.1063 * (2*c) - (ℓ 0.6224 - ℓ 0.5161)) } := by
  have x : Eight.chosen.x = priceX := priceX_eq.symm
  have j : Eight.chosen.j = 0.5161 - priceX := by norm_num [priceX,Eight.chosen]
  have a : Eight.chosen.a = 0.2490 := by norm_num [Eight.chosen]
  have e : Eight.chosen.e = 0.5684 - priceX := by norm_num [priceX,Eight.chosen]
  have h : Eight.chosen.h = 0.6471 - priceX := by norm_num [priceX,Eight.chosen]
  have b : Eight.chosen.b = 0.6539 - priceX := by norm_num [priceX,Eight.chosen]
  have i : Eight.chosen.i = 0.1805 := by norm_num [Eight.chosen]
  have o : Eight.chosen.o = 0.1063 := by norm_num [Eight.chosen]
  simp only [Eight.supplements,Eight.Weights.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [x,Eight.localCost,ℓ]
    ring
  · rw [sum_j,x,j]
    simp only [Eight.localCost,ℓ]
    ring
  · rw [sum_j,price_y,a]
    simp only [Eight.localCost,ℓ]
    ring
  · rw [sum_e,x,e,price_y]
    simp only [Eight.localCost,ℓ,n₁]
    ring
  · rw [sum_h,x,h,price_y,price_c]
    simp only [Eight.localCost,ℓ,n₂,n₁]
    ring
  · rw [sum_b,x,b,price_d,leaf_rate]
    simp only [Eight.localCost,ℓ,n₃]
    ring
  · rw [sum_e,price_c,price_y,i]
    simp only [Eight.localCost,ℓ,n₁]
    ring
  · rw [sum_j,price_d,o]
    simp only [Eight.localCost,ℓ]
    ring

private theorem last_part (c s t : ℝ) : Eight.lastLocal (Eight.supplements law c) s t =
    ((vecZ s t).scale c).plus (minus (vecZ' c s t) (vecZ'' s t)) := by
  rw [supplements_eq]
  simp only [Eight.lastLocal,price_y,price_c,price_d,vecZ,vecZ',vecZ'',minus,Six.scale,Six.plus,
    Six.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring

private theorem whole_part (c s t : ℝ) : Eight.wholeLocal (Eight.supplements law c) s t =
    ((vecC s t).scale c).plus (minus (vecC' c s t) (vecC'' s t)) := by
  rw [supplements_eq,Eight.wholeLocal,cat_scaled (oneSix s t)]
  simp only [price_y,vecC,vecC',vecC'',minus,Six.scale,Six.plus,Six.cat,Six.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring

/-- Insert (52), (eq:child), into c W^ϖ and (51), (eq:blue), into the other side. -/
private theorem same_finite {c x l t : ℝ} {A Q B Z C Z₁ Z₂ C₁ C₂ : Six}
    (child : Q = ((A.cat ((Q.scale x).plus Z)).plus C).withStart 1 t)
    (blue : B = (A.cat Q).withStart 1 t) :
    (Q.scale c).plus
      (((A.cat (minus (minus Z₁ Z₂) (Q.scale l))).plus (minus C₁ C₂)).scale t) =
    (B.scale (c*x-l)).plus (Six.withStart (c-(c*x-l)) t
      ((A.cat ((Z.scale c).plus (minus Z₁ Z₂))).plus ((C.scale c).plus (minus C₁ C₂)))) := by
  have q₁ := congrArg Six.empty child
  have q₂ := congrArg Six.single child
  have q₃ := congrArg Six.val child
  have q₄ := congrArg Six.l child
  have q₅ := congrArg Six.tree child
  have q₆ := congrArg Six.ll child
  simp only [Six.scale,Six.plus,Six.cat,Six.withStart] at q₁ q₂ q₃ q₄ q₅ q₆
  rw [blue]
  simp only [minus,Six.scale,Six.plus,Six.cat,Six.withStart,Six.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · linear_combination c * q₁
  · linear_combination c * q₂
  · linear_combination c * q₃
  · linear_combination c * q₄
  · linear_combination c * q₅
  · linear_combination c * q₆

/-- For s = y and t = θ(y) the vector P is the vector `directSix` from which the library computes
the slope. -/
theorem P_direct (c : ℝ) {y : ℝ} (hy : y ∈ Ioo 0 y₀) :
    P c y (θ y) = Eight.directSix law c y (θ y) := by
  have small := curve_one hy
  have size := curve_fifth hy
  have child := turn.regular.weighted_list hy hy.1 le_rfl small size
  have blue := turn.regular.blue hy hy.1.le le_rfl
  rw [Eight.childStep,← vecZ_eq,← vecC_eq,← priceX_eq] at child
  rw [(P_formula c (.inr ⟨y,hy.2,hy.1,le_rfl,rfl⟩)).2,
    turn.regular.local_split law c hy small size,Pex,
    vecW_eq hy hy.1.le le_rfl weight_star,vecA_eq hy hy.1.le le_rfl Eight.weight_one,
    vecW_eq hy hy.1.le le_rfl weight_sibling,sibling_eq,star_eq,Eight.finitePart,last_part,
    whole_part,supplements_eq,same_finite child blue]
  exact plus_comm _ _

/-- info: 'PaperLower.small_contributions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms small_contributions
/-- info: 'PaperLower.P_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms P_formula
/-- info: 'PaperLower.P_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms P_direct

end
end PaperLower
