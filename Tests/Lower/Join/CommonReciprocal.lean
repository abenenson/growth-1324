module

public import Growth1324.Lower.Markers.Cells.SourceBounds
public import Tests.Support.Shared.Refuses

/-! # Hostile controls

Each statement removes or alters one ingredient and shows what breaks. Numeric models use
only the abstract relations `R = β + κ*S` and `0 ≤ β ≤ S(l) ≤ S(r)`. They are not production
values. `refuses` tests only that a term has a wrong type. -/
@[expose] public section
namespace Domino.Motif.Eight
open Weights Set
noncomputable section

variable {T Y : ℝ → ℝ} {w D s l r t : ℝ} {m : Menu} (f : Frozen m)

/-! ## The left pin -/

/-- The size floor is needed: at `t = 17/100` the same test has the other sign. -/
theorem left_time_control : 0 < redDiv (17/100) (19/100) := by
  unfold redDiv
  apply pos_of_mul_pos_right _ (by norm_num : (0:ℝ) ≤ 19/100)
  rw [denominator _ _ _ (by norm_num)]
  norm_num [Weights.U,Weights.L,Weights.m,Weights.ell,Weights.y,Weights.c,Weights.d,chosen]

/-- Below the red zero the wanted right sign is false, for every slot. -/
theorem Turn.left_control (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hr : r ∈ Ioo 0 w) (le : r ≤ p (T w)) (i : Option ℕ) : ¬ 0 ≤ siteDiv i (T w) r :=
  not_le.mpr ((h.below_red o hr le i).trans_lt (neg_neg_of_pos h.size_pos))

/-! ## Same-slice anchor -/

/-- Correcting a read by `κ*X` recovers the total exactly when `X` is already the state sum
(or the gain is zero). A same-slice solve that builds `X` from a guess assumes the answer. -/
theorem Turn.same_slice_circular (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Ioo 0 w) (X : ℝ) :
    readBeta s (T w) (weightedB₁ f s (T w))-siteRatio s (T w)*X = betaV f (T w) ↔
      siteRatio s (T w) = 0 ∨ X = stateSum f s (T w) := by
  have e := h.weighted_residual f o hs
  constructor
  · intro k
    have z : siteRatio s (T w)*(X-stateSum f s (T w)) = 0 := by
      linear_combination e - k
    exact (mul_eq_zero.mp z).imp id sub_eq_zero.mp
  rintro (z|z)
  · linear_combination e + (stateSum f s (T w)-X)*z
  linear_combination e - siteRatio s (T w)*z

/-! ## Order and coordinates -/

/-- A tree bound cannot stand in for a pair bound, and reversed order must not elaborate. -/
theorem Turn.order_control (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Ioo 0 w) {A B : Six} (e : SeenLE A B) :
    readBeta s (T w) A ≤ readBeta s (T w) B := by
  have _ : readBeta s (T w) A ≤ readBeta s (T w) B :=
    h.readBeta_mono o hs (SeenLE.mk e.v e.l e.tr e.ll)
  refuses exact h.readBeta_mono o hs (SeenLE.mk e.v e.l e.tr e.tr)
  refuses
    have _ : readBeta s (T w) B ≤ readBeta s (T w) A := h.readBeta_mono o hs e
  exact h.readBeta_mono o hs e

/-- Exchanging the two slices, or the two ends of the box, must not elaborate. The slices are
variables here, so the rejection does not depend on comparing real numerals. The reads are
generalized before the second test, so it fails on the order of the ends and not on unfolding. -/
theorem Turn.box_control (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hl : l ∈ Ioo 0 w) (hr : r ∈ Ioo 0 w)
    (lo : siteDiv (some 0) (T w) l ≤ 0) (hi : 0 ≤ siteDiv (some 0) (T w) r)
    {B C : Six} (u : SeenLE B (weightedB₁ f l (T w))) (v : SeenLE (weightedB₁ f r (T w)) C) :
    betaV f (T w) ∈ Icc (readBeta l (T w) B) (readBeta r (T w) C) := by
  refuses
    have _ := h.betaV_box (l := l) (r := r) f o hr hl lo hi u v
  have box := h.betaV_box (l := l) (r := r) f o hl hr lo hi u v
  generalize readBeta l (T w) B = x, readBeta r (T w) C = y at box ⊢
  refuses
    have _ : betaV f (T w) ∈ Icc y x := box
  exact box

/-- `SeenLE` does not force the order of the empty slot. A six-slot order is a stronger demand. -/
theorem seen_forgets : ∃ A B : Six, SeenLE A B ∧ ¬ A.empty ≤ B.empty :=
  ⟨⟨1,0,0,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨le_rfl,le_rfl,le_rfl,le_rfl⟩,by norm_num⟩

/-- Equal visible slots in the right factor of `cat` do not suffice. -/
theorem right_needs_six : ∃ A B C : Six, seen B = seen C ∧ seen (A.cat B) ≠ seen (A.cat C) := by
  refine ⟨⟨0,0,0,1,0,0⟩,⟨0,0,0,0,0,0⟩,⟨1,0,0,0,0,0⟩,rfl,fun h ↦ ?_⟩
  have e := congrFun h 1
  norm_num [seen,Six.cat] at e

/-! ## Weights and gains, in the abstract model -/

/-- Model `β = S(l) = S(r) = 1`, gains `-9/25` and `1/50`. The secant inequality holds. Swapped
weights are false. -/
theorem weights_control :
    (19:ℝ)*1 ≤ 1*(1-9/25)+18*(1+1/50) ∧ ¬ (19:ℝ)*1 ≤ 18*(1-9/25)+1*(1+1/50) := by
  norm_num

/-- In the same model, a left gain rounded the wrong way (`a = 1/5`) is false. -/
theorem rounding_control :
    ¬ (1/5+1/50:ℝ)*1 ≤ 1/50*(1-9/25)+1/5*(1+1/50) := by
  norm_num

/-- In the same model, a left read that is low by `1/10` breaks the bound unless its budget is
added back. The gain cannot absorb it. -/
theorem budget_control :
    ¬ (19:ℝ)*1 ≤ (1-9/25-1/10)+18*(1+1/50) ∧
      (19:ℝ)*1 ≤ ((1-9/25-1/10)+1/10)+18*(1+1/50) := by
  norm_num

/-- The secant and the sharp bound at `487/1000` do not dominate one another once the gains
are only bounded. First model: `S = (1,2)`, gains `(-219/1000,6/25)`. Second model:
`S = (2,2)`, gains `(-9/25,1/4)`. Both respect the certified gain bounds and `β = 1`. So the
cell takes the minimum of both. -/
theorem no_dominance :
    (25*(1+6/25*2)/31:ℝ) < (2*(1-219/1000)+3*(1+6/25*2))/5 ∧
      ((2*(1-9/25*2)+3*(1+1/4*2))/5:ℝ) < 25*(1+1/4*2)/31 := by
  norm_num

/-- With zero right gain the secant says nothing new. -/
theorem zero_gain (a β x z : ℝ) : (a+0)*β ≤ 0*x+a*z ↔ a*β ≤ a*z := by
  rw [add_zero,zero_mul,zero_add]

/-! ## The right sign test -/

/-- The test fails at `1/3`. -/
theorem right_marker_control :
    ¬ ((178/1000 : ℝ)*(488/1000-1/3)*(chosen.x/(1/3*(487/1000))-71/100) ≤ 98/1000) := by
  norm_num [chosen]

/-- The lower bound on `chosen.L` is needed at `7/20`. -/
theorem right_linear_control :
    ¬ ((178/1000 : ℝ)*(488/1000-7/20)*(chosen.x/(7/20*(487/1000))-0) ≤ 98/1000) := by
  norm_num [chosen]

/-- The endpoint value of the other slot (at most `54/1000`) is too small for this test. -/
theorem right_slot_control :
    ¬ ((178/1000 : ℝ)*(488/1000-7/20)*(chosen.x/(7/20*(487/1000))-71/100) ≤ 54/1000) := by
  norm_num [chosen]

end
end Domino.Motif.Eight

/-! ## Controls at the first crossing and on cells -/

namespace Domino.Motif.Eight.Trajectory
open Station Spatial Set
noncomputable section

variable {g : ℝ → Point} {w D : ℝ}

/-- `39/200` is on the wrong side of the red zero, and the test sees it. -/
theorem FirstCrossing.pin_control (h : FirstCrossing g w D) :
    ¬ (39/200 : ℝ) ≤ Eight.p (size8 g w) ∧ 0 < redDiv (size8 g w) (39/200) := by
  have a : Eight.p (size8 g w) < 39/200 := h.sharp_pin.2.trans (by norm_num)
  exact ⟨not_le.mpr a,
    red_pos_of_right h.turn.size_pos.le h.turn.upper (by norm_num) (by norm_num) a⟩

/-- The lower slice is outside the right interval, and its divisor is not nonnegative. -/
theorem FirstCrossing.slices_control (h : FirstCrossing g w D) :
    (19/100 : ℝ) ∉ Ico (7/20) w ∧ ¬ 0 ≤ siteDiv (some 0) (size8 g w) (19/100) := by
  refine ⟨fun k ↦ ?_,h.turn.left_control h.off h.left_mem h.left_pin.le (some 0)⟩
  have e := k.1
  norm_num at e

/-- A cell with reversed ends holds nothing, so swapped slices cannot pass silently. -/
theorem cell_ordered {q : ℕ} {c : Compact.Cell q} {r : ℝ} (h : Bound c r) : c.lo ≤ c.hi := by
  exact_mod_cast h.mem.1.trans h.mem.2

/-- Outward rounding, including negative numerators. -/
theorem rounding_cells : cellCeil 7 2 = 4 ∧ cellCeil (-7) 2 = -3 ∧
    cellFloor 7 2 = 3 ∧ cellFloor (-7) 2 = -4 := by
  decide

/-- A bad final operand spoils these examples of `capCell` and `liftCell`. -/
theorem cap_flag : (capCell 1 1 2 (⟨0,5,true⟩ : Compact.Cell 0) ⟨0,5,true⟩ ⟨0,5,false⟩).ok =
      false ∧
    (liftCell 1 2 (⟨0,5,true⟩ : Compact.Cell 0) ⟨0,5,false⟩).ok = false := by
  decide

/-- Replacing the rounded-up quotient by the rounded-down one loses a true value:
`2*x ≤ y` with `x = 7/2`, `y = 7`. -/
theorem cap_direction : Bound (⟨7,7,true⟩ : Compact.Cell 0) 7 ∧ (2:ℝ)*(7/2) ≤ 7 ∧
    ¬ (7/2:ℝ) ≤ ((cellFloor 7 2 : ℤ):ℝ) := by
  have e : cellFloor 7 2 = 3 := by decide
  refine ⟨⟨rfl,?_⟩,by norm_num,?_⟩
  · norm_num [Compact.Cell.Holds,Compact.scale]
  rw [e]
  norm_num

/-- A kernel cell belongs to its slice. -/
theorem kernel_moves :
    BlockDiv.csAt BlockDiv.lowCell ≠ BlockDiv.csAt BlockDiv.nearCell ∧
      BlockDiv.csAt BlockDiv.nearCell ≠ BlockDiv.csAt BlockDiv.farCell ∧
      BlockDiv.dtAt BlockDiv.lowCell ≠ BlockDiv.dtAt BlockDiv.farCell := by
  decide +kernel

/-- Setting the `single` response to zero changes the coefficient of `l`. -/
theorem single_matters : BlockDiv.seeLAt BlockDiv.lowCell ≠
    (BlockDiv.dlAt BlockDiv.lowCell+
      (WideTime.tBox.v*BlockDiv.seeE*(WideTime.yB.v*BlockDiv.dtAt BlockDiv.lowCell+
        BlockDiv.dllAt BlockDiv.lowCell))/BlockDiv.seeDen)/BlockDiv.seeDen := by
  decide +kernel

/-- A missing page and a doubled page are both rejected. -/
theorem missing_page : ¬ Pages ({0,1} : Finset ℕ) ({0} : Finset ℕ) (fun k ↦ {k}) := by
  intro h
  exact absurd h.cover (by decide)

theorem double_page : ¬ Pages ({0} : Finset ℕ) ({0,1} : Finset ℕ) (fun _ ↦ {0}) := by
  intro h
  have d := h.apart (by simp : (0:ℕ) ∈ (({0,1} : Finset ℕ) : Set ℕ))
    (by simp : (1:ℕ) ∈ (({0,1} : Finset ℕ) : Set ℕ)) (by decide)
  simp [Function.onFun] at d

/-- One end of the bracket is not enough for the promoted client. Stated for abstract ends, so
the rejection never unfolds a concrete cell. -/
theorem ends_control {q : ℕ} {m : Menu} (f : Frozen m) {a : Terms q} {x y : ℝ}
    (hb : betaV f actual.point.2.1 ∈ Icc x y) (L : TermFacts a (atAnchor f x))
    (U : TermFacts a (atAnchor f y)) : TermFacts a (promotedTotal f) := by
  refuses
    exact (promoted_cells f hb (anchorCells_of_terms f L) (anchorCells_of_terms f L)).1
  exact (promoted_cells f hb (anchorCells_of_terms f L) (anchorCells_of_terms f U)).1

end
end Domino.Motif.Eight.Trajectory
