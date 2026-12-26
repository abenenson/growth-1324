module

public import Growth1324.Lower.Analytic.Turn.Station.Comparisons

/-! # Ordered partial derivatives without a size derivative tower -/
@[expose] public section
namespace Domino.Motif.Eight.Station
open Forest Weights Filter Topology Set
noncomputable section

/-- Analytic and nonnegative, with monotone values in all three coordinates. -/
structure Base (f : Point → ℝ) : Prop where
  an : ∀ x ∈ rect, AnalyticAt ℝ f x
  nn : ∀ x ∈ rect, 0 ≤ f x
  mono : MonotoneOn f rect

/-- At each successor require only marker and vertical partials. -/
def Ordered : ℕ → (Point → ℝ) → Prop
  | 0, f => Base f
  | n+1, f => Base f ∧ ∀ i, Ordered n (part i f)

variable {n : ℕ} {f g : Point → ℝ} {c : ℝ}

theorem Ordered.base (h : Ordered n f) : Base f := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem Ordered.lower (h : Ordered (n+1) f) : Ordered n f := by
  induction n generalizing f with
  | zero => exact h.1
  | succ n ih => exact ⟨h.1,fun i ↦ ih (h.2 i)⟩

/-- Full germs are needed to transfer the next partial at the faces. -/
theorem Ordered.transfer (h : Ordered n f)
    (e : ∀ x ∈ rect, f =ᶠ[𝓝 x] g) : Ordered n g := by
  have aux {f g : Point → ℝ} (h : Base f) (e : ∀ x ∈ rect, f =ᶠ[𝓝 x] g) : Base g := by
    refine ⟨fun x hx ↦ (h.an x hx).congr (e x hx),fun x hx ↦ ?_,?_⟩
    · rw [← (e x hx).eq_of_nhds]
      exact h.nn x hx
    intro x hx y hy le
    rw [← (e x hx).eq_of_nhds,← (e y hy).eq_of_nhds]
    exact h.mono hx hy le
  induction n generalizing f g with
  | zero => exact aux h.base e
  | succ n ih =>
    refine ⟨aux h.base e,fun i ↦ ?_⟩
    have ee (x : Point) (hx : x ∈ rect) : part i f =ᶠ[𝓝 x] part i g := by
      filter_upwards [(e x hx).eventually_nhds] with y hy
      unfold part
      rw [(show f =ᶠ[𝓝 y] g from hy).fderiv_eq]
    exact ih (h.2 i) ee

theorem Base.add (a : Base f) (b : Base g) : Base (fun x ↦ f x + g x) := by
  exact ⟨fun x hx ↦ (a.an x hx).add (b.an x hx),fun x hx ↦ add_nonneg (a.nn x hx) (b.nn x hx),
    fun _ hx _ hy l ↦ add_le_add (a.mono hx hy l) (b.mono hx hy l)⟩

theorem Base.mul (a : Base f) (b : Base g) : Base (fun x ↦ f x * g x) := by
  exact ⟨fun x hx ↦ (a.an x hx).mul (b.an x hx),fun x hx ↦ mul_nonneg (a.nn x hx) (b.nn x hx),
    fun x hx y hy l ↦ mul_le_mul (a.mono hx hy l) (b.mono hx hy l) (b.nn x hx) (a.nn y hy)⟩

theorem Ordered.add (a : Ordered n f) (b : Ordered n g) :
    Ordered n (fun x ↦ f x + g x) := by
  induction n generalizing f g with
  | zero => exact a.base.add b.base
  | succ n ih =>
    refine ⟨a.base.add b.base,fun i ↦ (ih (a.2 i) (b.2 i)).transfer ?_⟩
    intro x hx
    filter_upwards [(a.base.an x hx).eventually_analyticAt,
      (b.base.an x hx).eventually_analyticAt] with y hy gy
    unfold part
    rw [fderiv_fun_add hy.differentiableAt gy.differentiableAt]
    rfl

theorem Ordered.mul (a : Ordered n f) (b : Ordered n g) :
    Ordered n (fun x ↦ f x * g x) := by
  induction n generalizing f g with
  | zero => exact a.base.mul b.base
  | succ n ih =>
    refine ⟨a.base.mul b.base,fun i ↦
      ((ih a.lower (b.2 i)).add (ih b.lower (a.2 i))).transfer ?_⟩
    intro x hx
    filter_upwards [(a.base.an x hx).eventually_analyticAt,
      (b.base.an x hx).eventually_analyticAt] with y hy gy
    unfold part
    rw [fderiv_fun_mul hy.differentiableAt gy.differentiableAt]
    rfl

theorem Base.invSub (a : Base f) (pos : ∀ x ∈ rect, 0 < c-f x) :
    Base (fun x ↦ (c-f x)⁻¹) := by
  exact ⟨fun x hx ↦ (analyticAt_const.sub (a.an x hx)).inv (pos x hx).ne',
    fun x hx ↦ (inv_pos.mpr (pos x hx)).le,fun _ hx y hy l ↦
      one_div_le_one_div_of_le (pos y hy) (sub_le_sub_left (a.mono hx hy l) c) |>
        fun h ↦ by simpa only [one_div] using h⟩

/-- Derivatives of the reciprocal are products with nonnegative factors. -/
theorem Ordered.invSub (a : Ordered n f) (pos : ∀ x ∈ rect, 0 < c-f x) :
    Ordered n (fun x ↦ (c-f x)⁻¹) := by
  induction n with
  | zero => exact a.base.invSub pos
  | succ n ih =>
    have r := ih a.lower
    refine ⟨a.base.invSub pos,fun i ↦ ((r.mul r).mul (a.2 i)).transfer ?_⟩
    intro x hx
    have j := a.base.an x hx
    filter_upwards [j.eventually_analyticAt,
      (continuousAt_const.sub j.continuousAt).eventually_ne (pos x hx).ne'] with y hy nz
    have d := ((hasDerivAt_id' (c-f y)).inv nz).comp_hasFDerivAt y
      ((hy.differentiableAt.const_sub c).hasFDerivAt)
    have e : fderiv ℝ (fun u ↦ (c-f u)⁻¹) y =
        (-1/(c-f y)^2) • fderiv ℝ (fun u ↦ c-f u) y := d.fderiv
    unfold part
    rw [e,fderiv_const_sub,smul_apply,neg_apply,
      smul_eq_mul]
    simp only [div_eq_mul_inv,← inv_pow]
    ring

end
end Domino.Motif.Eight.Station
