import Tests.Paper.SecondHalfDefinitions

/-! # Appendix D.1, the kernel 𝒦

A vector has six coordinates, one for each of the functions 𝟏_{U=∅}, 𝟏_{U=•}, m_s, S₁, S₂, S₃.
In `Six` they are called `empty`, `single`, `val`, `l`, `tree`, `ll`. The product ⊛ of the page is
`Six.cat`, and the vector 𝐝 is `unitSix`. The vectors A_∅, A_•, W_•, W_{•(•)} and W_{••} of the
small forests are `pureSix`, `oneSix`, `leafSix`, `twigSix` and `twoSix`. -/
namespace PaperLower
open Domino Domino.Motif
open Domino.Motif.Eight (Six unitSix pureSix oneSix leafSix twigSix twoSix)
noncomputable section

/-- The coefficient c₁ of Appendix D.1. -/
def c₁ (s : ℝ) : ℝ := 0.7651 * (1 + 0.5684 * (s / priceX)) - 0.5161 * (1+s)
/-- The coefficient c₂ of Appendix D.1. -/
def c₂ (s : ℝ) : ℝ := 0.7489 * (1 + 0.6471 * (s / priceX)) - 0.5684 * (1+s)
/-- The coefficient c₃ of Appendix D.1. -/
def c₃ (s : ℝ) : ℝ := 0.6224 * (1 + 0.6539 * (s / priceX)) - 0.5161 * (1+s)

/-- 𝗁_s, the number after (50), (eq:red). -/
def hₛ (s t : ℝ) : ℝ :=
  1 - t * (1 + 0.5161 * (s / priceX)) - t^2 * c₁ s - t^3 * (0.7651 * c₂ s + c₃ s)

/-- 𝗃_s(W), the linear function after (50), (eq:red). -/
def jₛ (s t : ℝ) (W : Six) : ℝ :=
  W.val + (t * c₁ s + t^2 * (0.7651 * c₂ s + c₃ s)) * W.l + t * c₂ s * W.tree + t * c₃ s * W.ll

/-- The vector Z after (52), (eq:child). -/
def vecZ (s t : ℝ) : Six :=
  (((unitSix.scale (0.5161 - priceX)).plus
    ((leafSix s t).scale ((0.5684 - priceX) * 0.7651))).plus
    ((twigSix s t).scale ((0.6471 - priceX) * 0.7489))).plus
    ((twoSix s t).scale ((0.6539 - priceX) * 0.6224))

/-- The vector C after (52), (eq:child). -/
def vecC (s t : ℝ) : Six :=
  ((pureSix s t).cat ((unitSix.scale 0.2490).plus ((leafSix s t).scale (0.1805 * 0.7651)))).plus
    ((oneSix s t).scale 0.1063)

/-- 𝒦(s,t,a), Appendix D.1. `kernel_system` shows that it is 𝗃_s(W) - 𝗁_s a. -/
def 𝒦 (s t a : ℝ) : ℝ := Eight.kernel8 (s,t,a)

/-- The equations that determine W from s, t and a. They are the two given coordinates of A, the
equations A(M) = W(M) + A(RM) for the functions M other than 𝟏_{U=∅} and m_s, (51), (eq:blue) and
(52), (eq:child), where Q stands for W^ϖ. The coordinate of A at 𝟏_{U=∅} is known by symmetry. It is
A_∅(1), which is `Eight.u t`. -/
structure KernelSystem (s t a : ℝ) (A W Q : Six) : Prop where
  known : A.empty = Eight.u t
  value : A.val = a
  single : A.single = W.single + t * A.empty
  first : A.l = W.l + t * A.val
  second : A.tree = W.tree + 0.7651 * t * A.l
  third : A.ll = W.ll + t * A.l
  blue : W = unitSix.plus ((A.cat Q).scale t)
  child : Q = unitSix.plus
    (((A.cat ((Q.scale priceX).plus (vecZ s t))).plus (vecC s t)).scale t)

theorem hₛ_eq (s t : ℝ) : hₛ s t = Eight.chosen.H s t := by
  simp only [hₛ,c₁,c₂,c₃,priceX,Eight.Weights.H,Eight.Weights.dl,Eight.Weights.dt,
    Eight.Weights.dll,Eight.Weights.leafExtra,Eight.Weights.treeExtra,Eight.Weights.twoExtra,
    Eight.Weights.m,Eight.Weights.ell,Eight.Weights.y,Eight.Weights.c,Eight.Weights.d,
    Eight.chosen]
  ring

theorem jₛ_eq (s t : ℝ) (W : Six) : jₛ s t W = Eight.chosen.J s t W := by
  simp only [jₛ,c₁,c₂,c₃,priceX,Eight.Weights.J,Eight.Weights.dl,Eight.Weights.dt,
    Eight.Weights.dll,Eight.Weights.leafExtra,Eight.Weights.treeExtra,Eight.Weights.twoExtra,
    Eight.Weights.m,Eight.Weights.y,Eight.Weights.c,Eight.Weights.d,Eight.chosen]
  ring

theorem kₛ_eq (s t : ℝ) (hs : s ≠ 0) : kₛ s t = Eight.chosen.cs s t := by
  rw [kₛ,Eight.Weights.cs,priceX_eq]
  field_simp
  ring

private theorem price_y : Eight.chosen.y = 0.7651 := by
  norm_num [Eight.Weights.y,Eight.chosen]

theorem vecZ_eq (s t : ℝ) : vecZ s t = Eight.lastSix s t := by
  have j : 0.5161 - priceX = Eight.chosen.j := by norm_num [priceX,Eight.chosen]
  have e : (0.5684 - priceX) * 0.7651 = Eight.chosen.e * Eight.chosen.y := by
    norm_num [priceX,Eight.Weights.y,Eight.chosen]
  have h : (0.6471 - priceX) * 0.7489 = Eight.chosen.h * Eight.chosen.c := by
    norm_num [priceX,Eight.Weights.c,Eight.chosen]
  have b : (0.6539 - priceX) * 0.6224 = Eight.chosen.b * Eight.chosen.d := by
    norm_num [priceX,Eight.Weights.d,Eight.chosen]
  rw [vecZ,Eight.lastSix,j,e,h,b]

theorem cat_scaled (A : Six) (c : ℝ) : A.cat (unitSix.scale c) = A.scale c := by
  simp [Six.cat,Six.scale,unitSix,mul_comm]

theorem vecC_eq (s t : ℝ) : vecC s t = Eight.wholeSix s t := by
  have a : (0.2490 : ℝ) = Eight.chosen.a := by norm_num [Eight.chosen]
  have i : 0.1805 * 0.7651 = Eight.chosen.i * Eight.chosen.y := by
    norm_num [Eight.Weights.y,Eight.chosen]
  have o : (0.1063 : ℝ) = Eight.chosen.o := by norm_num [Eight.chosen]
  rw [vecC,Eight.wholeSix,cat_scaled,a,i,o]

theorem start_eq (t : ℝ) (V : Six) : unitSix.plus (V.scale t) = V.withStart 1 t := by
  simp [Six.plus,Six.scale,Six.withStart,unitSix]

/-! ### The elimination -/

private theorem same_six {A B : Six} (a : A.empty = B.empty) (b : A.single = B.single)
    (c : A.val = B.val) (d : A.l = B.l) (e : A.tree = B.tree) (f : A.ll = B.ll) : A = B := by
  cases A
  cases B
  simp only [Six.mk.injEq]
  exact ⟨a,b,c,d,e,f⟩

/-- A linear equation for one coordinate of W^ϖ has a solution. -/
private theorem simple_exists {t b : ℝ} (z c : ℝ) (ne : Eight.simpleDen t b ≠ 0) :
    ∃ q, q = 1 + t * (b * (Eight.chosen.x * q + z) + c) := by
  obtain ⟨q,h⟩ : ∃ q, q * Eight.simpleDen t b = 1 + t * (b * z + c) :=
    ⟨_,div_mul_cancel₀ _ ne⟩
  refine ⟨q,mul_right_cancel₀ ne ?_⟩
  rw [Eight.simpleDen] at h ⊢
  linear_combination (1 - t * b * Eight.chosen.x) * h

/-- A linear system for one coordinate of A and of W^ϖ has a solution. -/
private theorem pair_exists {t b q z : ℝ} (r u : ℝ) (ne : Eight.coupledDen t b q z ≠ 0) :
    ∃ a y, a = r + t * (a * q + b * y) ∧
      y = u + t * (a * (Eight.chosen.x * q + z) + b * Eight.chosen.x * y) := by
  obtain ⟨a,h₁⟩ : ∃ a, a * Eight.coupledDen t b q z = Eight.simpleDen t b * r + t * b * u :=
    ⟨_,div_mul_cancel₀ _ ne⟩
  obtain ⟨y,h₂⟩ : ∃ y, y * Eight.coupledDen t b q z =
      (1 - t * q) * u + t * (Eight.chosen.x * q + z) * r := ⟨_,div_mul_cancel₀ _ ne⟩
  refine ⟨a,y,mul_right_cancel₀ ne ?_,mul_right_cancel₀ ne ?_⟩
  · rw [Eight.coupledDen,Eight.simpleDen] at h₁ h₂ ⊢
    linear_combination (1 - t * q) * h₁ - t * b * h₂
  · rw [Eight.coupledDen,Eight.simpleDen] at h₁ h₂ ⊢
    linear_combination (1 - t * b * Eight.chosen.x) * h₂ - t * (Eight.chosen.x * q + z) * h₁

/-- The coordinates in the order in which the page finds them. Each formula contains only
coordinates from the lines before. -/
private structure Steps (s t a : ℝ) (A Q : Six) : Prop where
  empty : Q.empty = Eight.simpleQ t (Eight.u t) (Eight.lastSix s t).empty (Eight.wholeSix s t).empty
  val : Q.val = Eight.simpleQ t a (Eight.lastSix s t).val (Eight.wholeSix s t).val
  single : A.single = Eight.solveA t (Eight.u t) Q.empty (Eight.lastSix s t).empty (t * Eight.u t)
      (t * (Eight.u t * (Eight.lastSix s t).single + (Eight.wholeSix s t).single)) ∧
    Q.single = Eight.solveQ t (Eight.u t) Q.empty (Eight.lastSix s t).empty (t * Eight.u t)
      (t * (Eight.u t * (Eight.lastSix s t).single + (Eight.wholeSix s t).single))
  first : A.l = Eight.solveA t a Q.empty (Eight.lastSix s t).empty (t * a)
      (t * (a * (Eight.lastSix s t).l + (Eight.wholeSix s t).l)) ∧
    Q.l = Eight.solveQ t a Q.empty (Eight.lastSix s t).empty (t * a)
      (t * (a * (Eight.lastSix s t).l + (Eight.wholeSix s t).l))
  second : A.tree = Eight.solveA t a Q.empty (Eight.lastSix s t).empty (t * Eight.chosen.y * A.l)
      (t * (a * (Eight.lastSix s t).tree + (Eight.wholeSix s t).tree)) ∧
    Q.tree = Eight.solveQ t a Q.empty (Eight.lastSix s t).empty (t * Eight.chosen.y * A.l)
      (t * (a * (Eight.lastSix s t).tree + (Eight.wholeSix s t).tree))
  third : A.ll = Eight.solveA t a Q.empty (Eight.lastSix s t).empty (t * A.l * Q.single + t * A.l)
      (t * (A.l * (Eight.chosen.x * Q.single + (Eight.lastSix s t).single) +
        a * (Eight.lastSix s t).ll + (Eight.wholeSix s t).ll)) ∧
    Q.ll = Eight.solveQ t a Q.empty (Eight.lastSix s t).empty (t * A.l * Q.single + t * A.l)
      (t * (A.l * (Eight.chosen.x * Q.single + (Eight.lastSix s t).single) +
        a * (Eight.lastSix s t).ll + (Eight.wholeSix s t).ll))

section
variable {s t a : ℝ} {A W Q : Six}

private theorem blue_coordinates (h : KernelSystem s t a A W Q) :
    W.single = t * (Eight.u t * Q.single + A.single * Q.empty) ∧ W.val = 1 + t * (a * Q.val) ∧
    W.l = t * (A.l * Q.empty + a * Q.l) ∧ W.tree = t * (A.tree * Q.empty + a * Q.tree) ∧
    W.ll = t * (A.ll * Q.empty + A.l * Q.single + a * Q.ll) := by
  have e := h.blue.trans (start_eq t _)
  rw [e]
  simp only [Six.withStart,Six.cat,h.known,h.value,and_self]

private theorem steps (safe : Eight.safeAt s t a) (h : KernelSystem s t a A W Q) :
    Steps s t a A Q := by
  have e := h.child.trans (start_eq t _)
  rw [vecZ_eq,vecC_eq,priceX_eq] at e
  have c₁ := congrArg Six.empty e
  have c₂ := congrArg Six.single e
  have c₃ := congrArg Six.val e
  have c₄ := congrArg Six.l e
  have c₅ := congrArg Six.tree e
  have c₆ := congrArg Six.ll e
  simp only [Six.cat,Six.withStart,Six.plus,Six.scale,h.known,h.value] at c₁ c₂ c₃ c₄ c₅ c₆
  obtain ⟨w₁,_,w₂,w₃,w₄⟩ := blue_coordinates h
  have a₁ := h.single
  have a₂ := h.first
  have a₃ := h.second
  have a₄ := h.third
  rw [h.known] at a₁
  rw [h.value] at a₂
  rw [← price_y] at a₃
  obtain ⟨d₁,d₂,d₃,d₄⟩ := safe
  have q := Eight.solve_simple d₁ c₁
  rw [← q] at d₃ d₄
  exact ⟨q,Eight.solve_simple d₂ c₃,
    Eight.solve_pair d₃ (by linear_combination a₁ + w₁) (by linear_combination c₂),
    Eight.solve_pair d₄ (by linear_combination a₂ + w₂) (by linear_combination c₄),
    Eight.solve_pair d₄ (by linear_combination a₃ + w₃) (by linear_combination c₅),
    Eight.solve_pair d₄ (by linear_combination a₄ + w₄) (by linear_combination c₆)⟩

private theorem system_exists (safe : Eight.safeAt s t a) :
    ∃ V : Six × Six × Six, KernelSystem s t a V.1 V.2.1 V.2.2 := by
  obtain ⟨d₁,d₂,d₃,d₄⟩ := safe
  obtain ⟨q,hq⟩ := simple_exists (Eight.lastSix s t).empty (Eight.wholeSix s t).empty d₁
  obtain ⟨v,hv⟩ := simple_exists (Eight.lastSix s t).val (Eight.wholeSix s t).val d₂
  rw [← Eight.solve_simple d₁ hq] at d₃ d₄
  obtain ⟨a₁,q₁,h₁,k₁⟩ := pair_exists (t * Eight.u t)
    (t * (Eight.u t * (Eight.lastSix s t).single + (Eight.wholeSix s t).single)) d₃
  obtain ⟨a₂,q₂,h₂,k₂⟩ := pair_exists (t * a)
    (t * (a * (Eight.lastSix s t).l + (Eight.wholeSix s t).l)) d₄
  obtain ⟨a₃,q₃,h₃,k₃⟩ := pair_exists (t * Eight.chosen.y * a₂)
    (t * (a * (Eight.lastSix s t).tree + (Eight.wholeSix s t).tree)) d₄
  obtain ⟨a₄,q₄,h₄,k₄⟩ := pair_exists (t * a₂ * q₁ + t * a₂)
    (t * (a₂ * (Eight.chosen.x * q₁ + (Eight.lastSix s t).single) +
      a * (Eight.lastSix s t).ll + (Eight.wholeSix s t).ll)) d₄
  rw [price_y] at h₃
  refine ⟨(⟨Eight.u t,a₁,a,a₂,a₃,a₄⟩,unitSix.plus ((Six.cat ⟨Eight.u t,a₁,a,a₂,a₃,a₄⟩
    ⟨q,q₁,v,q₂,q₃,q₄⟩).scale t),⟨q,q₁,v,q₂,q₃,q₄⟩),rfl,rfl,?_,?_,?_,?_,rfl,?_⟩
  · simp only [Six.plus,Six.scale,Six.cat,unitSix]
    linear_combination h₁
  · simp only [Six.plus,Six.scale,Six.cat,unitSix]
    linear_combination h₂
  · simp only [Six.plus,Six.scale,Six.cat,unitSix]
    linear_combination h₃
  · simp only [Six.plus,Six.scale,Six.cat,unitSix]
    linear_combination h₄
  · rw [vecZ_eq,vecC_eq,priceX_eq]
    apply same_six <;> simp only [Six.plus,Six.scale,Six.cat,unitSix]
    · linear_combination hq
    · linear_combination k₁
    · linear_combination hv
    · linear_combination k₂
    · linear_combination k₃
    · linear_combination k₄

private theorem system_unique {A' W' Q' : Six} (safe : Eight.safeAt s t a)
    (h : KernelSystem s t a A W Q) (h' : KernelSystem s t a A' W' Q') :
    A = A' ∧ W = W' ∧ Q = Q' := by
  have g := steps safe h
  have g' := steps safe h'
  have e : Q.empty = Q'.empty := g.empty.trans g'.empty.symm
  have l : A.l = A'.l := by rw [g.first.1,g'.first.1,e]
  have q : Q.single = Q'.single := by rw [g.single.2,g'.single.2,e]
  have eA : A = A' := same_six (h.known.trans h'.known.symm)
    (by rw [g.single.1,g'.single.1,e]) (h.value.trans h'.value.symm) l
    (by rw [g.second.1,g'.second.1,e,l]) (by rw [g.third.1,g'.third.1,e,l,q])
  have eQ : Q = Q' := same_six e q (g.val.trans g'.val.symm)
    (by rw [g.first.2,g'.first.2,e]) (by rw [g.second.2,g'.second.2,e,l])
    (by rw [g.third.2,g'.third.2,e,l,q])
  exact ⟨eA,by rw [h.blue,h'.blue,eA,eQ],eQ⟩

/-- If the divisors of the elimination are not zero, then the equations have exactly one solution.
So W is a function of s, t and a. -/
theorem system_solution (safe : Eight.safeAt s t a) :
    ∃! V : Six × Six × Six, KernelSystem s t a V.1 V.2.1 V.2.2 := by
  refine existsUnique_of_exists_of_unique (system_exists safe) fun V V' h h' ↦ ?_
  obtain ⟨a,b,c⟩ := system_unique safe h h'
  exact Prod.ext a (Prod.ext b c)

/-- The definition of 𝒦 in Appendix D.1. If the vectors solve the equations and the divisors of
the elimination are not zero, then 𝒦(s,t,a) = 𝗃_s(W) - 𝗁_s a. This includes s = 0 and t = 0. By
`system_solution` there is exactly one solution. -/
theorem kernel_system (safe : Eight.safeAt s t a) (h : KernelSystem s t a A W Q) :
    𝒦 s t a = jₛ s t W - hₛ s t * a := by
  have g := steps safe h
  obtain ⟨_,w,_,_,_⟩ := blue_coordinates h
  have w₁ : W.l = A.l - t * a := by
    have e := h.first
    rw [h.value] at e
    linear_combination -e
  have w₂ : W.tree = A.tree - t * Eight.chosen.y * A.l := by
    rw [price_y]
    linear_combination -h.second
  have w₃ : W.ll = A.ll - t * A.l := by linear_combination -h.third
  have r : Eight.recovered t (Eight.u t) a (Eight.lastSix s t) (Eight.wholeSix s t) =
      ⟨0,0,W.val,W.l,W.tree,W.ll⟩ := by
    dsimp only [Eight.recovered]
    rw [← g.empty,← g.val,← g.single.2,← g.first.1,← g.second.1,← g.third.1,w,w₁,w₂,w₃]
  rw [jₛ_eq,hₛ_eq]
  change Eight.chosen.J s t (Eight.recovered t (Eight.u t) a (Eight.lastSix s t)
    (Eight.wholeSix s t)) - _ = _
  rw [r]
  simp only [Eight.Weights.J]

end

/-- 𝒦(0,0,a) = 1 - a, Section 5.2. -/
theorem kernel_origin (a : ℝ) : 𝒦 0 0 a = 1 - a := Eight.kernel8_axis a

/-- info: 'PaperLower.system_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms system_solution
/-- info: 'PaperLower.kernel_system' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kernel_system
/-- info: 'PaperLower.kernel_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kernel_origin

end
end PaperLower
