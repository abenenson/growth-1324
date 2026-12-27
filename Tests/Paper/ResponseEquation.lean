import Tests.Paper.KernelEquation

/-! # Section 5.4 and Appendix D.3, the equation (44), (eq:response)

The linear function 𝓛_y and the formula Ω(y) = 𝓛_y(P)/𝗄_y for 0 < y < y₀. The point is s = y,
t = θ(y), and the vectors A and W^ϖ are `vecA y (θ y) 1` and `vecW y (θ y) ϖ*`. -/
namespace PaperLower
open Domino Domino.Motif Domino.Checker.Direct.Cuts
open Domino.Motif.Eight (Six Point unitSix)
open Set
noncomputable section

/-! ### The linear equations for δA, δW and δW^ϖ -/

/-- The linear equations of Appendix D.3 that determine δA, δW and δQ from the source P, where Q
stands for W^ϖ. The coordinate of δA at 𝟏_{U=∅} is determined by δA = δW. -/
structure ResponseSystem (s t : ℝ) (A Q P δA δW δQ : Six) : Prop where
  value : δA.val = 0
  empty : δA.empty = δW.empty
  single : δA.single = δW.single + t * δA.empty
  first : δA.l = δW.l + t * δA.val
  second : δA.tree = δW.tree + 0.7651 * t * δA.l
  third : δA.ll = δW.ll + t * δA.l
  blue : δW = ((δA.cat Q).plus (A.cat δQ)).scale t
  child : δQ = P.plus (((δA.cat ((Q.scale priceX).plus (vecZ s t))).plus
    ((A.cat δQ).scale priceX)).scale t)

open Classical in
/-- 𝓛_y(P) = 𝗃_s(δW) for s = y and t = θ(y), Appendix D.3. By `response_solution` the linear
equations have exactly one solution for 0 < y < y₀. -/
def 𝓛 (y : ℝ) (P : Six) : ℝ :=
  if h : ∃ V : Six × Six × Six, ResponseSystem y (θ y) (vecA y (θ y) (fun _ ↦ 1))
      (vecW y (θ y) ϖstar) P V.1 V.2.1 V.2.2
    then jₛ y (θ y) h.choose.2.1 else 0

private theorem same_six {A B : Six} (a : A.empty = B.empty) (b : A.single = B.single)
    (c : A.val = B.val) (d : A.l = B.l) (e : A.tree = B.tree) (f : A.ll = B.ll) : A = B := by
  cases A
  cases B
  simp only [Six.mk.injEq]
  exact ⟨a,b,c,d,e,f⟩

private theorem one_solution {t b : ℝ} (r : ℝ) (ne : Eight.simpleDen t b ≠ 0) :
    ∃ y, y = r + t * (b * priceX * y) := by
  obtain ⟨y,h⟩ : ∃ y, y * Eight.simpleDen t b = r := ⟨_,div_mul_cancel₀ _ ne⟩
  refine ⟨y,?_⟩
  rw [Eight.simpleDen,← priceX_eq] at h
  linear_combination h

private theorem pair_solution {t b q z : ℝ} (r u : ℝ) (ne : Eight.coupledDen t b q z ≠ 0) :
    ∃ a y, a = r + t * (a * q + b * y) ∧ y = u + t * (a * (priceX * q + z) + b * priceX * y) := by
  obtain ⟨a,h₁⟩ : ∃ a, a * Eight.coupledDen t b q z = Eight.simpleDen t b * r + t * b * u :=
    ⟨_,div_mul_cancel₀ _ ne⟩
  obtain ⟨y,h₂⟩ : ∃ y, y * Eight.coupledDen t b q z =
      (1 - t * q) * u + t * (priceX * q + z) * r := ⟨_,div_mul_cancel₀ _ ne⟩
  refine ⟨a,y,mul_right_cancel₀ ne ?_,mul_right_cancel₀ ne ?_⟩
  · rw [Eight.coupledDen,Eight.simpleDen,← priceX_eq] at h₁ h₂ ⊢
    linear_combination (1 - t * q) * h₁ - t * b * h₂
  · rw [Eight.coupledDen,Eight.simpleDen,← priceX_eq] at h₁ h₂ ⊢
    linear_combination (1 - t * b * priceX) * h₂ - t * (priceX * q + z) * h₁

private theorem pair_unique {t b q z r u a y a' y' : ℝ} (ne : Eight.coupledDen t b q z ≠ 0)
    (h : a = r + t * (a * q + b * y) ∧ y = u + t * (a * (priceX * q + z) + b * priceX * y))
    (h' : a' = r + t * (a' * q + b * y') ∧
      y' = u + t * (a' * (priceX * q + z) + b * priceX * y')) : a = a' ∧ y = y' := by
  rw [priceX_eq] at h h'
  have k := Eight.solve_pair ne h.1 h.2
  have k' := Eight.solve_pair ne h'.1 h'.2
  exact ⟨k.1.trans k'.1.symm,k.2.trans k'.2.symm⟩

section
variable {s t : ℝ} {A Q P δA δW δQ : Six}

/-- The equations in the order in which the page solves them. -/
private theorem response_steps (h : ResponseSystem s t A Q P δA δW δQ) :
    (δA.empty = 0 + t * (δA.empty * Q.empty + A.empty * δQ.empty) ∧
      δQ.empty = P.empty + t * (δA.empty * (priceX * Q.empty + (vecZ s t).empty) +
        A.empty * priceX * δQ.empty)) ∧
    δQ.val = P.val + t * (A.val * priceX * δQ.val) ∧
    (δA.single = (t * δA.empty + t * (δA.empty * Q.single + A.single * δQ.empty)) +
        t * (δA.single * Q.empty + A.empty * δQ.single) ∧
      δQ.single = (P.single + t * (δA.empty * (priceX * Q.single + (vecZ s t).single) +
        priceX * (A.single * δQ.empty))) +
        t * (δA.single * (priceX * Q.empty + (vecZ s t).empty) +
          A.empty * priceX * δQ.single)) ∧
    (δA.l = t * (A.l * δQ.empty) + t * (δA.l * Q.empty + A.val * δQ.l) ∧
      δQ.l = (P.l + t * (priceX * (A.l * δQ.empty))) +
        t * (δA.l * (priceX * Q.empty + (vecZ s t).empty) + A.val * priceX * δQ.l)) ∧
    (δA.tree = (0.7651 * t * δA.l + t * (A.tree * δQ.empty)) +
        t * (δA.tree * Q.empty + A.val * δQ.tree) ∧
      δQ.tree = (P.tree + t * (priceX * (A.tree * δQ.empty))) +
        t * (δA.tree * (priceX * Q.empty + (vecZ s t).empty) + A.val * priceX * δQ.tree)) ∧
    (δA.ll = (t * δA.l + t * (δA.l * Q.single + A.ll * δQ.empty + A.l * δQ.single)) +
        t * (δA.ll * Q.empty + A.val * δQ.ll) ∧
      δQ.ll = (P.ll + t * (δA.l * (priceX * Q.single + (vecZ s t).single) +
        priceX * (A.ll * δQ.empty + A.l * δQ.single))) +
        t * (δA.ll * (priceX * Q.empty + (vecZ s t).empty) + A.val * priceX * δQ.ll)) := by
  have b₁ := congrArg Six.empty h.blue
  have b₂ := congrArg Six.single h.blue
  have b₄ := congrArg Six.l h.blue
  have b₅ := congrArg Six.tree h.blue
  have b₆ := congrArg Six.ll h.blue
  have c₁ := congrArg Six.empty h.child
  have c₂ := congrArg Six.single h.child
  have c₃ := congrArg Six.val h.child
  have c₄ := congrArg Six.l h.child
  have c₅ := congrArg Six.tree h.child
  have c₆ := congrArg Six.ll h.child
  simp only [Six.cat,Six.plus,Six.scale,h.value] at b₁ b₂ b₄ b₅ b₆ c₁ c₂ c₃ c₄ c₅ c₆
  have a₄ := h.first
  rw [h.value] at a₄
  refine ⟨⟨?_,?_⟩,?_,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩
  · linear_combination h.empty + b₁
  · linear_combination c₁
  · linear_combination c₃
  · linear_combination h.single + b₂
  · linear_combination c₂
  · linear_combination a₄ + b₄
  · linear_combination c₄
  · linear_combination h.second + b₅
  · linear_combination c₅
  · linear_combination h.third + b₆
  · linear_combination c₆

private theorem system_solvable (P : Six) (n₁ : Eight.coupledDen t A.empty Q.empty
      (vecZ s t).empty ≠ 0) (n₂ : Eight.simpleDen t A.val ≠ 0)
    (n₃ : Eight.coupledDen t A.val Q.empty (vecZ s t).empty ≠ 0) :
    ∃ V : Six × Six × Six, ResponseSystem s t A Q P V.1 V.2.1 V.2.2 := by
  obtain ⟨a₁,q₁,h₁,k₁⟩ := pair_solution 0 P.empty n₁
  obtain ⟨q₃,k₃⟩ := one_solution P.val n₂
  obtain ⟨a₂,q₂,h₂,k₂⟩ := pair_solution (t * a₁ + t * (a₁ * Q.single + A.single * q₁))
    (P.single + t * (a₁ * (priceX * Q.single + (vecZ s t).single) + priceX * (A.single * q₁))) n₁
  obtain ⟨a₄,q₄,h₄,k₄⟩ := pair_solution (t * (A.l * q₁)) (P.l + t * (priceX * (A.l * q₁))) n₃
  obtain ⟨a₅,q₅,h₅,k₅⟩ := pair_solution (0.7651 * t * a₄ + t * (A.tree * q₁))
    (P.tree + t * (priceX * (A.tree * q₁))) n₃
  obtain ⟨a₆,q₆,h₆,k₆⟩ := pair_solution
    (t * a₄ + t * (a₄ * Q.single + A.ll * q₁ + A.l * q₂))
    (P.ll + t * (a₄ * (priceX * Q.single + (vecZ s t).single) +
      priceX * (A.ll * q₁ + A.l * q₂))) n₃
  refine ⟨(⟨a₁,a₂,0,a₄,a₅,a₆⟩,((Six.cat ⟨a₁,a₂,0,a₄,a₅,a₆⟩ Q).plus
    (A.cat ⟨q₁,q₂,q₃,q₄,q₅,q₆⟩)).scale t,⟨q₁,q₂,q₃,q₄,q₅,q₆⟩),rfl,?_,?_,?_,?_,?_,rfl,?_⟩
  · simp only [Six.plus,Six.scale,Six.cat]
    linear_combination h₁
  · simp only [Six.plus,Six.scale,Six.cat]
    linear_combination h₂
  · simp only [Six.plus,Six.scale,Six.cat]
    linear_combination h₄
  · simp only [Six.plus,Six.scale,Six.cat]
    linear_combination h₅
  · simp only [Six.plus,Six.scale,Six.cat]
    linear_combination h₆
  · apply same_six <;> simp only [Six.plus,Six.scale,Six.cat]
    · linear_combination k₁
    · linear_combination k₂
    · linear_combination k₃
    · linear_combination k₄
    · linear_combination k₅
    · linear_combination k₆

private theorem system_same {δA' δW' δQ' : Six} (n₁ : Eight.coupledDen t A.empty Q.empty
      (vecZ s t).empty ≠ 0) (n₂ : Eight.simpleDen t A.val ≠ 0)
    (n₃ : Eight.coupledDen t A.val Q.empty (vecZ s t).empty ≠ 0)
    (h : ResponseSystem s t A Q P δA δW δQ) (h' : ResponseSystem s t A Q P δA' δW' δQ') :
    δA = δA' ∧ δW = δW' ∧ δQ = δQ' := by
  obtain ⟨a₁,a₃,a₂,a₄,a₅,a₆⟩ := response_steps h
  obtain ⟨b₁,b₃,b₂,b₄,b₅,b₆⟩ := response_steps h'
  obtain ⟨e₁,f₁⟩ := pair_unique n₁ a₁ b₁
  have f₃ : δQ.val = δQ'.val := by
    apply mul_right_cancel₀ n₂
    rw [Eight.simpleDen,← priceX_eq]
    linear_combination a₃ - b₃
  rw [e₁,f₁] at a₂
  obtain ⟨e₂,f₂⟩ := pair_unique n₁ a₂ b₂
  rw [f₁] at a₄
  obtain ⟨e₄,f₄⟩ := pair_unique n₃ a₄ b₄
  rw [e₄,f₁] at a₅
  obtain ⟨e₅,f₅⟩ := pair_unique n₃ a₅ b₅
  rw [e₄,f₁,f₂] at a₆
  obtain ⟨e₆,f₆⟩ := pair_unique n₃ a₆ b₆
  have eA : δA = δA' := same_six e₁ e₂ (h.value.trans h'.value.symm) e₄ e₅ e₆
  have eQ : δQ = δQ' := same_six f₁ f₂ f₃ f₄ f₅ f₆
  exact ⟨eA,by rw [h.blue,h'.blue,eA,eQ],eQ⟩

end

/-! ### The solution on the curve -/

section
variable {y : ℝ}

private theorem on_curve (hy : y ∈ Ioo 0 y₀) : Used y (θ y) := .inr ⟨y,hy.2,hy.1,le_rfl,rfl⟩

private theorem curve_divisors (hy : y ∈ Ioo 0 y₀) :
    Eight.coupledDen (θ y) (vecA y (θ y) (fun _ ↦ 1)).empty (vecW y (θ y) ϖstar).empty
      (vecZ y (θ y)).empty ≠ 0 ∧
    Eight.simpleDen (θ y) (vecA y (θ y) (fun _ ↦ 1)).val ≠ 0 ∧
    Eight.coupledDen (θ y) (vecA y (θ y) (fun _ ↦ 1)).val (vecW y (θ y) ϖstar).empty
      (vecZ y (θ y)).empty ≠ 0 := by
  have h : Used y (θ y) ∨ AtEnd y (θ y) := .inl (on_curve hy)
  have k := series_system h
  obtain ⟨d₁,d₂,d₃,d₄⟩ := divisors_ne h
  have c := congrArg Six.empty (k.child.trans (start_eq (θ y) _))
  rw [vecZ_eq,vecC_eq,priceX_eq] at c
  simp only [Six.cat,Six.withStart,Six.plus,Six.scale,k.known] at c
  rw [← Eight.solve_simple d₁ c] at d₃ d₄
  rw [k.known,k.value,vecZ_eq]
  exact ⟨d₃,d₂,d₄⟩

/-- For 0 < y < y₀ and every vector P the linear equations have exactly one solution. -/
theorem response_solution (hy : y ∈ Ioo 0 y₀) (P : Six) :
    ∃! V : Six × Six × Six, ResponseSystem y (θ y) (vecA y (θ y) (fun _ ↦ 1))
      (vecW y (θ y) ϖstar) P V.1 V.2.1 V.2.2 := by
  obtain ⟨n₁,n₂,n₃⟩ := curve_divisors hy
  refine existsUnique_of_exists_of_unique (system_solvable P n₁ n₂ n₃) fun V V' h h' ↦ ?_
  obtain ⟨a,b,c⟩ := system_same n₁ n₂ n₃ h h'
  exact Prod.ext a (Prod.ext b c)

private theorem response_chosen (hy : y ∈ Ioo 0 y₀) (P : Six) :
    ∃ δA δW δQ, ResponseSystem y (θ y) (vecA y (θ y) (fun _ ↦ 1)) (vecW y (θ y) ϖstar) P
      δA δW δQ ∧ 𝓛 y P = jₛ y (θ y) δW := by
  have h := (response_solution hy P).exists
  exact ⟨h.choose.1,h.choose.2.1,h.choose.2.2,h.choose_spec,dite_eq_left h⟩

/-- 𝓛_y(P) is a linear function of P. -/
theorem response_linear (hy : y ∈ Ioo 0 y₀) (a b : ℝ) (P P' : Six) :
    𝓛 y ((P.scale a).plus (P'.scale b)) = a * 𝓛 y P + b * 𝓛 y P' := by
  obtain ⟨A₁,W₁,Q₁,h₁,e₁⟩ := response_chosen hy P
  obtain ⟨A₂,W₂,Q₂,h₂,e₂⟩ := response_chosen hy P'
  obtain ⟨A₃,W₃,Q₃,h₃,e₃⟩ := response_chosen hy ((P.scale a).plus (P'.scale b))
  obtain ⟨n₁,n₂,n₃⟩ := curve_divisors hy
  have h : ResponseSystem y (θ y) (vecA y (θ y) (fun _ ↦ 1)) (vecW y (θ y) ϖstar)
      ((P.scale a).plus (P'.scale b)) ((A₁.scale a).plus (A₂.scale b))
      ((W₁.scale a).plus (W₂.scale b)) ((Q₁.scale a).plus (Q₂.scale b)) := by
    have b₁ := h₁.blue
    have b₂ := h₂.blue
    have c₁ := h₁.child
    have c₂ := h₂.child
    constructor
    · simp only [Six.plus,Six.scale,h₁.value,h₂.value,mul_zero,add_zero]
    · simp only [Six.plus,Six.scale,h₁.empty,h₂.empty]
    · simp only [Six.plus,Six.scale]
      linear_combination a * h₁.single + b * h₂.single
    · simp only [Six.plus,Six.scale]
      linear_combination a * h₁.first + b * h₂.first
    · simp only [Six.plus,Six.scale]
      linear_combination a * h₁.second + b * h₂.second
    · simp only [Six.plus,Six.scale]
      linear_combination a * h₁.third + b * h₂.third
    · rw [b₁,b₂]
      apply same_six <;> simp only [Six.plus,Six.scale,Six.cat] <;> ring
    · refine (congrArg₂ (fun U V : Six ↦ (U.scale a).plus (V.scale b)) c₁ c₂).trans ?_
      apply same_six <;> simp only [Six.plus,Six.scale,Six.cat] <;> ring
  rw [e₁,e₂,e₃,(system_same n₁ n₂ n₃ h₃ h).2.1]
  simp only [jₛ,Six.plus,Six.scale]
  ring

/-! ### The response of the library -/

/-- 𝓛_y(P)/𝗄_y is the response from which the library computes the slope. -/
theorem response_eq (hy : y ∈ Ioo 0 y₀) (P : Six) :
    1 / kₛ y (θ y) * 𝓛 y P = Eight.responseMap ((y,θ y,Y y),Eight.pack P) := by
  obtain ⟨δA,δW,δQ,h,e⟩ := response_chosen hy P
  have pos : 0 < θ y := θ_pos (Ioo_subset_Ioc_self hy)
  have point : Used y (θ y) ∨ AtEnd y (θ y) := .inl (on_curve hy)
  have k := series_system point
  have red := (eq_red (.inl ⟨on_curve hy,one_bounded.grows⟩)).2.2
  have value : 𝓕 y (θ y) = Y y := (lemma22_curve.series y (Ioo_subset_Ioc_self hy)).2
  have safe := divisors_ne point
  rw [value] at safe
  have cs : 0 < Eight.chosen.cs y (θ y) :=
    mul_pos (mul_pos Eight.x_pos pos) (add_pos one_pos (one_div_pos.mpr hy.1))
  have y₁ : Eight.chosen.y = 0.7651 := by norm_num [Eight.Weights.y,Eight.chosen]
  have empties : (vecA y (θ y) (fun _ ↦ 1)).empty = (vecW y (θ y) (fun _ ↦ 1)).empty := by
    obtain ⟨T,V,w,x,reg,hx,p,le,_,f,_⟩ := used_regular (on_curve hy)
    have r := (reg.red Eight.weight_one hx p le).empty
    rwa [f,← used_vecA (on_curve hy) Eight.weight_one,
      ← used_vecW (on_curve hy) Eight.weight_one] at r
  have v : Eight.Variation y (θ y) (Eight.lastSix y (θ y)) (Eight.wholeSix y (θ y))
      (P.scale (θ y)⁻¹) (vecA y (θ y) (fun _ ↦ 1)) (vecW y (θ y) (fun _ ↦ 1))
      (vecW y (θ y) ϖstar) δA δW δQ (A (θ y) (fun _ ↦ 1) (fun _ ↦ 1))
      (Eight.chosen.J y (θ y) δW / Eight.chosen.cs y (θ y)) := by
    refine ⟨?_,⟨empties,?_,k.first,?_,k.third,?_⟩,k.blue.trans (start_eq _ _),?_,
      ⟨h.empty,?_,h.first,?_,h.third,?_⟩,?_,?_⟩
    · rw [k.known,k.value,value]
      exact safe
    · rw [k.single,empties]
    · rw [k.second,y₁]
      ring
    · rw [hₛ_eq,jₛ_eq,kₛ_eq _ _ hy.1.ne'] at red
      exact red
    · have c := k.child.trans (start_eq _ _)
      rwa [vecZ_eq,vecC_eq,priceX_eq] at c
    · rw [h.single,h.empty]
    · rw [h.second,y₁]
      ring
    · rw [h.value,mul_zero,mul_div_cancel₀ _ cs.ne',sub_self]
    · refine h.blue.trans ?_
      simp only [Eight.markedW,Six.withStart,Six.scale,zero_add]
    · refine h.child.trans ?_
      have i : θ y * (θ y)⁻¹ = 1 := mul_inv_cancel₀ pos.ne'
      rw [vecZ_eq,priceX_eq,Eight.markedQ]
      generalize (θ y)⁻¹ = r at i ⊢
      apply same_six <;> simp only [Six.withStart,Six.plus,Six.scale,Six.cat]
      · linear_combination -P.empty * i
      · linear_combination -P.single * i
      · linear_combination -P.val * i
      · linear_combination -P.l * i
      · linear_combination -P.tree * i
      · linear_combination -P.ll * i
  have d := v.kick
  rw [v.empty_shift,h.value,k.known,k.value,value] at d
  simp only [mul_zero,sub_zero] at d
  have diff := Eight.tilt_diff (z := ((y,θ y,Y y) : Point)) (curve_one hy) pos
    (curve_fifth hy).le safe (Eight.pack P)
  have l := diff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id' (0 : ℝ))) rfl
  have j : Eight.chosen.J y (θ y) δW =
      fderiv ℝ (Eight.tilt ((y,θ y,Y y),Eight.pack P)) 0 (0,1) := d.unique l
  rw [e,jₛ_eq,kₛ_eq _ _ hy.1.ne',j]
  exact one_div_mul_eq_div _ _

/-- (44), (eq:response), Ω(y) = 𝓛_y(P)/𝗄_y for 0 < y < y₀, where Ω(y) = A_{μ*}(1) at t = θ(y). The
series Ω(y) converges, and the equations that define 𝓛_y(P) have exactly one solution. -/
theorem eq_response (c : ℝ) (hy : y ∈ Ioo 0 y₀) :
    Summable (fun p ↦ |pairTerm (θ y) (μstar c) (fun _ ↦ 1) p|) ∧
    (∃! V : Six × Six × Six, ResponseSystem y (θ y) (vecA y (θ y) (fun _ ↦ 1))
      (vecW y (θ y) ϖstar) (P c y (θ y)) V.1 V.2.1 V.2.2) ∧
    A (θ y) (μstar c) (fun _ ↦ 1) = 1 / kₛ y (θ y) * 𝓛 y (P c y (θ y)) := by
  have safe := Eight.Station.safe_rect.safe (curve_region ⟨hy.1.le,hy.2.le⟩)
  have m := turn.map_pair law c hy safe
  have e : storedTerm (θ y) (μstar c) (fun _ ↦ 1) =
      fun p : Pair ↦ θ y^Motif.size p * Eight.reference p * Eight.mark law c p.1 := by
    funext p
    simp only [storedTerm,μstar,μ_mirror,mul_one]
  rw [← e] at m
  have h := hasSum_pairs.mpr m
  refine ⟨h.summable.abs,response_solution hy _,?_⟩
  rw [response_eq hy,P_direct c hy]
  exact h.tsum_eq

end

/-- info: 'PaperLower.response_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms response_solution
/-- info: 'PaperLower.response_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms response_linear
/-- info: 'PaperLower.response_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms response_eq
/-- info: 'PaperLower.eq_response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_response

end
end PaperLower
