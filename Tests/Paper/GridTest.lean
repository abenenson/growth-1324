import Tests.Paper.ChargeFunction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The grid test

Appendix C, the proof of Lemma 19, (48) and Table 7. -/

namespace PaperLower
open Domino.Transport (avg)
open Finset
noncomputable section

/-- k_c(u,w) = c² ∫₀¹ (1-r)/(1+rcuw) dr. -/
def kc (c u w : ℝ) : ℝ := c^2 * ∫ r in (0:ℝ)..1, (1-r) / (1+r*c*u*w)

/-- The point (i-24)/32 of the grid, 0 ≤ i ≤ 64. -/
def gridPoint (i : Fin 65) : ℝ := ((i.val:ℝ) - 24) / 32

theorem kc_eq {c u w : ℝ} (hc : 0 ≤ c) (hc' : c < 16/15) (hu : -(3/4) ≤ u ∧ u ≤ 5/4)
    (hw : -(3/4) ≤ w ∧ w ≤ 5/4) : kc c u w = Domino.Transport.kernel c u w := by
  have product : -(15/16) ≤ u*w := by
    linarith only [mul_nonneg (neg_le_iff_add_nonneg.mp hu.1) (neg_le_iff_add_nonneg.mp hw.1),
      mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hw.2)]
  have hz : -1 < c*u*w := by
    linarith only [hc',mul_le_mul_of_nonneg_left product hc]
  have den {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) : 0 < 1 + r*(c*u*w) := by
    rcases hr.1.eq_or_lt with h|h
    · simp [← h]
    · linarith only [hr.2,mul_lt_mul_of_pos_left hz h]
  have interval : Set.uIcc (0:ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  have cont : ContinuousOn (Domino.Transport.slope (c*u*w)) (Set.uIcc 0 1) := by
    rw [interval]
    exact ContinuousOn.div (continuousOn_const.sub continuousOn_id)
      (continuousOn_const.add (continuousOn_id.mul continuousOn_const)) fun r hr ↦ (den hr).ne'
  have value := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr ↦ Domino.Transport.derivative hz (interval ▸ hr)) cont.intervalIntegrable
  have same : (fun r : ℝ ↦ (1-r) / (1+r*c*u*w)) = Domino.Transport.slope (c*u*w) := by
    funext r
    rw [Domino.Transport.slope,show r*c*u*w = r*(c*u*w) by ring]
  have start : Domino.Transport.path (c*u*w) 0 = 0 := by simp [Domino.Transport.path]
  rw [kc,same,value,start,sub_zero,Domino.Transport.kernel]

/-- One number c on one interval. If the numbers L_u and H_u are upper bounds for k_c(u,w) at
w = -3/4 and at w = 5/4 and the tests for all pairs hold at both ends l and h, then (48) holds for
l ≤ ζ ≤ h, always with the same A_u and C_u. -/
private theorem of_corners {c l h : ℝ} {L H : Fin 65 → ℝ} (hc : 0 ≤ c) (hc' : c < 16/15)
    (left : ∀ i, Domino.Transport.kernel c (gridPoint i) (-(3/4)) ≤ L i)
    (right : ∀ i, Domino.Transport.kernel c (gridPoint i) (5/4) ≤ H i)
    (testL : Domino.Transport.corners gridPoint L H c l)
    (testH : Domino.Transport.corners gridPoint L H c h) :
    ∃ A C : Fin 65 → ℝ,
      (∀ i, kc c (gridPoint i) (-(3/4)) ≤ A i + C i * (-(3/4)) ∧
        kc c (gridPoint i) (5/4) ≤ A i + C i * (5/4)) ∧
      ∀ ζ : ℝ, l ≤ ζ → ζ ≤ h → ∀ q : Fin 65 → ℝ, (∀ i, 0 ≤ q i) → ∑ i, q i = 1 →
        0 ≤ c*ζ^2 - ∑ i, q i * A i - (∑ i, q i * C i) * ∑ i, q i * gridPoint i -
          γ*(ζ - ∑ i, q i * aScore (gridPoint i))^2 := by
  let A := Domino.Transport.intercept L H
  let C := Domino.Transport.gradient L H
  refine ⟨A,C,fun i ↦ ⟨?_,?_⟩,fun ζ hl hh q nn tot ↦ ?_⟩
  · rw [kc_eq (u := gridPoint i) hc hc' (Domino.Transport.Grid.bounds i) ⟨le_rfl,by norm_num⟩]
    refine (left i).trans_eq ?_
    simp only [A,C,Domino.Transport.intercept,Domino.Transport.gradient]
    ring
  · rw [kc_eq (u := gridPoint i) hc hc' (Domino.Transport.Grid.bounds i) ⟨by norm_num,le_rfl⟩]
    refine (right i).trans_eq ?_
    simp only [A,C,Domino.Transport.intercept,Domino.Transport.gradient]
    ring
  · have small : c ≤ Domino.Transport.γ := by
      unfold Domino.Transport.γ
      linarith only [hc']
    have test := Domino.Transport.interval q nn tot gridPoint A C
      (fun i ↦ Domino.Transport.coeff (gridPoint i)) l h ζ Domino.Transport.γ c
      Domino.Transport.gamma_pos.le small hl hh testL testH
    have inner (i : Fin 65) : ∑ j, q j * (A i + C i * gridPoint j) =
        A i + C i * ∑ j, q j * gridPoint j := by
      calc
        _ = ∑ j, (q j * A i + C i * (q j * gridPoint j)) := sum_congr rfl fun _ _ ↦ by ring
        _ = _ := by rw [sum_add_distrib,← sum_mul,tot,one_mul,← mul_sum]
    have double : ∑ i, q i * ∑ j, q j * (A i + C i * gridPoint j) =
        ∑ i, q i * A i + (∑ i, q i * C i) * ∑ i, q i * gridPoint i := by
      calc
        _ = ∑ i, (q i * A i + q i * C i * ∑ j, q j * gridPoint j) :=
          sum_congr rfl fun i _ ↦ by rw [inner i]; ring
        _ = _ := by rw [sum_add_distrib,← sum_mul]
    rw [double] at test
    simp only [aScore_eq,γ_eq]
    unfold avg at test
    linarith only [test]

/-- (48), (eq:quad): for 0.37 ≤ ζ ≤ 5.27 there are a number c with 0 ≤ c < 16/15 and, for each grid point u, a
linear function A_u + C_u w that is at least k_c(u,w) at w = -3/4 and at w = 5/4, such that
cζ² - 𝔼A_Q - 𝔼C_Q 𝔼Q - γ(ζ - 𝔼a(Q))² ≥ 0 for every law q of Q on the grid. On the page q is the law of Q
weighted with Q²/v. The proof there covers every probability vector q, and so does this statement. -/
theorem eq_quad {ζ : ℝ} (lo : 0.37 ≤ ζ) (hi : ζ ≤ 5.27) :
    ∃ (c : ℝ) (A C : Fin 65 → ℝ), 0 ≤ c ∧ c < 16/15 ∧
      (∀ i, kc c (gridPoint i) (-(3/4)) ≤ A i + C i * (-(3/4)) ∧
        kc c (gridPoint i) (5/4) ≤ A i + C i * (5/4)) ∧
      ∀ q : Fin 65 → ℝ, (∀ i, 0 ≤ q i) → ∑ i, q i = 1 →
        0 ≤ c*ζ^2 - ∑ i, q i * A i - (∑ i, q i * C i) * ∑ i, q i * gridPoint i -
          γ*(ζ - ∑ i, q i * aScore (gridPoint i))^2 := by
  obtain ⟨c,l,h,L,H,hc,hc',hl,hh,left,right,testL,testH⟩ :=
    Domino.Transport.Grid.cover ζ (le_trans (by norm_num) lo) (hi.trans (by norm_num))
  obtain ⟨A,C,ends,test⟩ := of_corners hc hc' left right testL testH
  exact ⟨c,A,C,hc,hc',ends,test ζ hl hh⟩

/-! ### Table 7 -/

/-- A row of Table 7. The numbers are the printed ones: `left` and `right` are 1000 times the ends
of the interval for ζ, and `c` is 10000 times the number c that is used there. -/
structure QuadRow where
  left : ℕ
  right : ℕ
  c : ℕ

/-- Table 7, (tab:zeta). -/
def quadTable : List QuadRow := [
  ⟨370,610,2617⟩, ⟨610,729,5071⟩, ⟨729,772,5776⟩, ⟨772,798,5988⟩,
  ⟨798,818,6108⟩, ⟨818,835,6195⟩, ⟨835,845,6259⟩, ⟨845,858,6345⟩,
  ⟨858,907,6537⟩, ⟨907,1186,7358⟩, ⟨1186,5270,10400⟩]

/-- The library has a list of prices for each row, and its test of this list has been passed. -/
private theorem row_checked {r : QuadRow} (hr : r ∈ quadTable) :
    ∃ ps, Domino.Transport.Grid.check r.c r.left r.right ps = true := by
  simp only [quadTable,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,Domino.Transport.Grid.checked370⟩
  · exact ⟨_,Domino.Transport.Grid.checked610⟩
  · exact ⟨_,Domino.Transport.Grid.checked729⟩
  · exact ⟨_,Domino.Transport.Grid.checked772⟩
  · exact ⟨_,Domino.Transport.Grid.checked798⟩
  · exact ⟨_,Domino.Transport.Grid.checked818⟩
  · exact ⟨_,Domino.Transport.Grid.checked835⟩
  · exact ⟨_,Domino.Transport.Grid.checked845⟩
  · exact ⟨_,Domino.Transport.Grid.checked858⟩
  · exact ⟨_,Domino.Transport.Grid.checked907⟩
  · exact ⟨_,Domino.Transport.Grid.checked1186⟩

/-- The intervals of Table 7 cover 0.37 ≤ ζ ≤ 5.27. -/
private theorem table_covers {ζ : ℝ} (lo : 0.37 ≤ ζ) (hi : ζ ≤ 5.27) :
    ∃ r ∈ quadTable, (r.left:ℝ)/1000 ≤ ζ ∧ ζ ≤ (r.right:ℝ)/1000 := by
  have start : ((370:ℕ):ℝ)/1000 ≤ ζ := le_trans (by norm_num) lo
  have stop : ζ ≤ ((5270:ℕ):ℝ)/1000 := hi.trans (by norm_num)
  rcases le_total ζ (((610:ℕ):ℝ)/1000) with h|h₁
  · exact ⟨⟨370,610,2617⟩,by simp [quadTable],start,h⟩
  rcases le_total ζ (((729:ℕ):ℝ)/1000) with h|h₂
  · exact ⟨⟨610,729,5071⟩,by simp [quadTable],h₁,h⟩
  rcases le_total ζ (((772:ℕ):ℝ)/1000) with h|h₃
  · exact ⟨⟨729,772,5776⟩,by simp [quadTable],h₂,h⟩
  rcases le_total ζ (((798:ℕ):ℝ)/1000) with h|h₄
  · exact ⟨⟨772,798,5988⟩,by simp [quadTable],h₃,h⟩
  rcases le_total ζ (((818:ℕ):ℝ)/1000) with h|h₅
  · exact ⟨⟨798,818,6108⟩,by simp [quadTable],h₄,h⟩
  rcases le_total ζ (((835:ℕ):ℝ)/1000) with h|h₆
  · exact ⟨⟨818,835,6195⟩,by simp [quadTable],h₅,h⟩
  rcases le_total ζ (((845:ℕ):ℝ)/1000) with h|h₇
  · exact ⟨⟨835,845,6259⟩,by simp [quadTable],h₆,h⟩
  rcases le_total ζ (((858:ℕ):ℝ)/1000) with h|h₈
  · exact ⟨⟨845,858,6345⟩,by simp [quadTable],h₇,h⟩
  rcases le_total ζ (((907:ℕ):ℝ)/1000) with h|h₉
  · exact ⟨⟨858,907,6537⟩,by simp [quadTable],h₈,h⟩
  rcases le_total ζ (((1186:ℕ):ℝ)/1000) with h|h₁₀
  · exact ⟨⟨907,1186,7358⟩,by simp [quadTable],h₉,h⟩
  exact ⟨⟨1186,5270,10400⟩,by simp [quadTable],h₁₀,stop⟩

/-- (48), (eq:quad), with the numbers c of Table 7. The intervals of the table cover
0.37 ≤ ζ ≤ 5.27. In each row 0 ≤ c < 16/15, and there is for each grid point u a linear function
A_u + C_u w that is at least k_c(u,w) at w = -3/4 and at w = 5/4. These functions are the same on
the whole interval. For every ζ in the closed interval and every probability vector q on the grid,
cζ² - 𝔼A_Q - 𝔼C_Q 𝔼Q - γ(ζ - 𝔼a(Q))² ≥ 0 with the c of this row. -/
theorem eq_quad_table :
    (∀ ζ : ℝ, 0.37 ≤ ζ → ζ ≤ 5.27 →
      ∃ r ∈ quadTable, (r.left:ℝ)/1000 ≤ ζ ∧ ζ ≤ (r.right:ℝ)/1000) ∧
    ∀ r ∈ quadTable, 0 ≤ (r.c:ℝ)/10000 ∧ (r.c:ℝ)/10000 < 16/15 ∧ ∃ A C : Fin 65 → ℝ,
      (∀ i, kc ((r.c:ℝ)/10000) (gridPoint i) (-(3/4)) ≤ A i + C i * (-(3/4)) ∧
        kc ((r.c:ℝ)/10000) (gridPoint i) (5/4) ≤ A i + C i * (5/4)) ∧
      ∀ ζ : ℝ, (r.left:ℝ)/1000 ≤ ζ → ζ ≤ (r.right:ℝ)/1000 →
        ∀ q : Fin 65 → ℝ, (∀ i, 0 ≤ q i) → ∑ i, q i = 1 →
          0 ≤ (r.c:ℝ)/10000*ζ^2 - ∑ i, q i * A i - (∑ i, q i * C i) * ∑ i, q i * gridPoint i -
            γ*(ζ - ∑ i, q i * aScore (gridPoint i))^2 := by
  refine ⟨fun ζ lo hi ↦ table_covers lo hi,fun r hr ↦ ?_⟩
  obtain ⟨ps,h⟩ := row_checked hr
  simp only [Domino.Transport.Grid.check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨_,hmax⟩,hp⟩,ha⟩,hb⟩ := h
  have hc : 0 ≤ (r.c:ℝ)/10000 := by positivity
  have hc' : (r.c:ℝ)/10000 < 16/15 := by
    have g : 15*(r.c:ℝ) < 160000 := by exact_mod_cast hmax
    linarith only [g]
  have left (i : Fin 65) : Domino.Transport.kernel ((r.c:ℝ)/10000) (gridPoint i) (-(3/4)) ≤
      Domino.Transport.Grid.low ps i := by
    apply Domino.Transport.Grid.guard_sound _ (hp i i.isLt).1
    unfold gridPoint
    push_cast
    ring
  have right (i : Fin 65) : Domino.Transport.kernel ((r.c:ℝ)/10000) (gridPoint i) (5/4) ≤
      Domino.Transport.Grid.high ps i := by
    apply Domino.Transport.Grid.guard_sound _ (hp i i.isLt).2
    unfold gridPoint
    push_cast
    ring
  exact ⟨hc,hc',of_corners hc hc' left right (Domino.Transport.Grid.endpoint_sound ha)
    (Domino.Transport.Grid.endpoint_sound hb)⟩

/-- info: 'PaperLower.kc_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kc_eq
/-- info: 'PaperLower.eq_quad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_quad
/-- info: 'PaperLower.eq_quad_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_quad_table

end
end PaperLower
