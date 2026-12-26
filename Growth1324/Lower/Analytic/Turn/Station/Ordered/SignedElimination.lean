module

public import Growth1324.Lower.Analytic.Turn.Station.Ordered.PositiveElimination
public import Growth1324.Lower.Analytic.Turn.Station.Ordered.Coordinates

/-! # Positive elimination with signed last sources -/
@[expose] public section
namespace Domino.Motif.Eight.Station
open Forest Weights Filter Topology Set
noncomputable section


abbrev Good := Ordered 2

variable {v q b z c r a : Point → ℝ}

theorem goodX : Good (fun _ ↦ chosen.x) := by
  exact ordered_const x_pos.le

theorem simple_good (hv : Good v) (hc : Good c)
    (hb : Good (fun x ↦ chosen.x + blend (T x) (z x) (c x)))
    (he : ∀ x ∈ rect, 0 < simpleDen (T x) (v x)) :
    Good (fun x ↦ chosen.x * simpleQ (T x) (v x) (z x) (c x) + z x) ∧
      Good (fun x ↦ simpleQ (T x) (v x) (z x) (c x)) := by
  have t := size_ord (n := 2)
  have p := ((t.mul hv).mul goodX).invSub (c := 1) he
  have lift := hb.mul p
  have ne (x : Point) (hx : x ∈ rect) :
      ∀ᶠ y in 𝓝 x, simpleDen (T y) (v y) ≠ 0 :=
    (continuousAt_const.sub (((t.base.an x hx).continuousAt.mul
      (hv.base.an x hx).continuousAt).mul continuousAt_const)).eventually_ne (he x hx).ne'
  constructor
  · apply lift.transfer
    intro x hx
    filter_upwards [ne x hx] with y hy
    exact (simple_weight _ _ _ _ hy).symm
  apply (((ordered_const zero_le_one).add (t.mul hc)).add ((t.mul hv).mul lift)).transfer
  intro x hx
  filter_upwards [ne x hx] with y hy
  exact (value_weight _ _ _ _ hy).symm

/-- For both choices of the free value variable. -/
structure Ratios (v q b : Point → ℝ) : Prop where
  row : Good (fun x ↦ simpleDen (T x) (v x) / coupledDen (T x) (v x) (q x) (b x))
  col : Good (fun x ↦ (1-T x*q x) / coupledDen (T x) (v x) (q x) (b x))
  det : Good (fun x ↦ (coupledDen (T x) (v x) (q x) (b x))⁻¹)
  nz : ∀ x ∈ rect, ∀ᶠ y in 𝓝 x, coupledDen (T y) (v y) (q y) (b y) ≠ 0

theorem ratios (hv : Good v) (hq : Good q) (hn : Good (fun x ↦ chosen.x*q x + b x))
    (he : ∀ x ∈ rect, 0 < simpleDen (T x) (v x))
    (ha : ∀ x ∈ rect, 0 < 1-T x*q x)
    (hd : ∀ x ∈ rect, 0 < coupledDen (T x) (v x) (q x) (b x)) : Ratios v q b := by
  let E := fun x ↦ simpleDen (T x) (v x)
  let A := fun x ↦ 1-T x*q x
  let D := fun x ↦ coupledDen (T x) (v x) (q x) (b x)
  have t := size_ord (n := 2)
  have e := (t.mul hv).mul goodX
  have k := t.mul hq
  have j := ((t.mul hv).mul t).mul hn
  have ei := e.invSub (c := 1) he
  have ai := k.invSub (c := 1) ha
  have ce (x : Point) (hx : x ∈ rect) : ContinuousAt E x :=
    continuousAt_const.sub (e.base.an x hx).continuousAt
  have ca (x : Point) (hx : x ∈ rect) : ContinuousAt A x :=
    continuousAt_const.sub (k.base.an x hx).continuousAt
  have row : Good (fun x ↦ E x / D x) := by
    refine ((k.add (j.mul ei)).invSub (c := 1) ?_).transfer ?_
    · intro x hx
      have u := div_pos (hd x hx) (he x hx)
      rw [coupledDen,sub_div,mul_div_cancel_right₀ _ (he x hx).ne',div_eq_mul_inv] at u
      rw [← sub_sub]
      exact u
    intro x hx
    filter_upwards [(ce x hx).eventually_ne (he x hx).ne'] with y hy
    exact (row_ratio (T y) (v y) (q y) (b y) hy).symm
  refine ⟨row,?_,?_,?_⟩
  · refine ((e.add (j.mul ai)).invSub (c := 1) ?_).transfer ?_
    · intro x hx
      have u := div_pos (hd x hx) (ha x hx)
      rw [coupledDen,sub_div,mul_div_cancel_left₀ _ (ha x hx).ne',div_eq_mul_inv] at u
      rw [← sub_sub]
      exact u
    intro x hx
    filter_upwards [(ca x hx).eventually_ne (ha x hx).ne'] with y hy
    exact (col_ratio (T y) (v y) (q y) (b y) hy).symm
  · apply (row.mul ei).transfer
    intro x hx
    filter_upwards [(ce x hx).eventually_ne (he x hx).ne'] with y hy
    change E y / D y * (E y)⁻¹ = (D y)⁻¹
    rw [div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ hy,one_mul]
  intro x hx
  have co : ContinuousAt D x := ((ca x hx).mul (ce x hx)).sub (j.base.an x hx).continuousAt
  exact co.eventually_ne (hd x hx).ne'

theorem Ratios.rowGood (h : Ratios v q b) (hv : Good v) (hr : Good r) (ha : Good a)
    (hz : Good (fun x ↦ -z x)) (hc : Good (fun x ↦ blend (T x) (z x) (c x))) :
    Good (fun x ↦ solveA (T x) (v x) (q x) (b x) (r x)
      (T x*(a x+v x*z x+c x))) := by
  have t := size_ord (n := 2)
  have i := ordered_const (n := 2) (inv_pos.mpr x_pos).le
  apply ((h.row.mul (hr.add (((t.mul hv).mul hz).mul i))).add
    (((t.mul hv).mul ((hc.mul i).add (t.mul ha))).mul h.det)).transfer
  intro x _
  filter_upwards with y
  exact (row_weight _ _ _ _ _ _ _ _).symm

theorem Ratios.singleGood (h : Ratios v q b) (hv : Good v)
    (hn : Good (fun x ↦ chosen.x*q x + b x)) (hz : Good (fun x ↦ -z x))
    (hc : Good (fun x ↦ blend (T x) (z x) (c x))) :
    Good (fun x ↦ chosen.x * solveQ (T x) (v x) (q x) (b x) (T x*v x)
      (T x*(v x*z x+c x)) + z x) := by
  have t := size_ord (n := 2)
  apply ((h.col.mul hc).add
    (((((t.mul hv).mul t).mul hn).mul (goodX.add hz)).mul h.det)).transfer
  intro x hx
  filter_upwards [h.nz x hx] with y hy
  exact (single_weight _ _ _ _ _ _ hy).symm

end
end Domino.Motif.Eight.Station
