module

public import Growth1324.Lower.Analytic.Turn.Station.Ordered.MonotoneRadical

/-! # The empty component and both feedback pivot triples -/
@[expose] public section
namespace Domino.Motif.Eight.Station
open Forest Weights Filter Topology Set
noncomputable section


variable {x : Point}

theorem empty_mix (x : Point) :
    chosen.x + blend (T x) (B x) (C x).empty = chosen.x*chosen.L (T x) := by
  rw [blend,(empty_parts x).1,(empty_parts x).2,L,ell,m]
  have h := x_pos.ne'
  field_simp
  ring

theorem empty_red_on (hx : x ∈ rect) : simpleDen (T x) (U0 x)*v (T x) = U0 x := by
  have t := time_mem hx
  have pp : 0 ≤ p (T x) := mul_nonneg (mul_nonneg t.1 x_pos.le) (red_bounds t).1.le
  have e : U0 x * (1+p (T x)) = v (T x) :=
    div_mul_cancel₀ _ (show 1+p (T x) ≠ 0 by linarith)
  unfold simpleDen
  unfold p at e
  linear_combination -e

theorem empty_balance (hx : x ∈ rect) : 1-T x*Q x = 1-(loss (T x)+beta (T x)*v (T x)) := by
  have h := (safe_rect.e x hx).ne'
  have q : Q x = 1 + T x*(C x).empty +
      T x*U0 x*((chosen.x+blend (T x) (B x) (C x).empty)*(simpleDen (T x) (U0 x))⁻¹) :=
    value_weight _ _ _ _ h
  rw [empty_mix] at q
  have prod : T x*U0 x*(chosen.x*chosen.L (T x)*(simpleDen (T x) (U0 x))⁻¹) =
      T x*v (T x)*(chosen.x*chosen.L (T x)) := by
    field_simp
    linear_combination -T x*chosen.x*chosen.L (T x)*(empty_red_on hx)
  rw [q,prod,(empty_parts x).2]
  unfold loss beta
  ring

theorem fullQEmpty8 (hx : x ∈ rect) : (fullQ x).empty = Q x := by
  have j := (u_identity (time_mem hx)).self_of_nhds.1
  rw [← empty_balance hx] at j
  have v : U0 x*(1-T x*Q x) = 1 := j
  have q : Q x * simpleDen (T x) (U0 x) = 1 + T x*(U0 x*B x+(C x).empty) :=
    div_mul_cancel₀ _ (safe_rect.e x hx).ne'
  unfold simpleDen at q
  change chosen.x*U0 x + (1-chosen.x + T x*(U0 x*B x+(C x).empty)) = Q x
  linear_combination chosen.x * v - q

theorem pure_range (hx : x ∈ rect) : pureValue (S x) (T x) ∈ Icc 0 (13/5) := by
  have t := time_mem hx
  obtain ⟨a,b,c,d⟩ := red_bounds t
  obtain ⟨_,l,m⟩ := bounds t.1 (time_hi t)
  have j : T x * chosen.L (T x) ≤ 9/50 :=
    (mul_le_of_le_one_right t.1 m).trans t.2
  have k0 := mul_nonneg (mul_nonneg t.1 l.le) a.le
  have i : 0 ≤ S x := hx.1.1
  have f : S x ≤ 1/2 := hx.2.1
  unfold pureValue
  have g := k_bound t.1 (time_hi t) (f.trans (by norm_num))
  refine ⟨(div_pos c g).le,(div_le_iff₀ g).mpr ?_⟩
  have q := mul_le_mul j b.le a.le (by norm_num)
  have w := mul_le_mul q f i (by norm_num)
  unfold k
  linarith only [d,w]
/-- At every point of `rect`, the three pivots are nonzero for each choice of frozen block. -/
theorem pivotsRect8 (hx : x ∈ rect) (i : Option ℕ) : (frozenBlock i x).Pivots := by
  have d {r : ℝ} (hr : r ∈ Icc 0 (13/5)) :
      1-T x*Q x - T x*r*(chosen.x + T x*B x) ≠ 0 := by
    rw [← coupled_eq]
    exact (coupled_lower hx hr.1 hr.2).ne'
  have y := pure_range hx
  cases i with
  | none =>
    simp only [Block.Pivots,Block.valDen,Block.den,frozenBlock,Six.scale,fullQEmpty8 hx,
      feedbackBlock,pureSix,restore,unitSix,mul_one]
    have j := d (r := 1) (by norm_num)
    rw [mul_one] at j
    exact ⟨j,(simple_lower hx y.2).ne',d y⟩
  | some n =>
    simp only [Block.Pivots,Block.valDen,Block.den,frozenBlock,Six.scale,fullQEmpty8 hx,
      feedbackBlock,zeroSix,zero_mul,sub_zero]
    exact ⟨(safe_rect.a x hx).ne',one_ne_zero,(safe_rect.a x hx).ne'⟩

end
end Domino.Motif.Eight.Station
