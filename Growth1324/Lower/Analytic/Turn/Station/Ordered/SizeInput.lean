module

public import Growth1324.Lower.Analytic.Turn.Station.RectangleGuards

/-! # A scalar size input and its first derivative -/
@[expose] public section
namespace Domino.Motif.Eight.Station
open Forest Weights Filter Topology Set
noncomputable section


/-- Closed time interval. -/
def times : Set ℝ := Icc 0 (9/50)

/-- The size derivative is an additional scalar input for cutValue. -/
structure Red (f : ℝ → ℝ) : Prop where
  an : ∀ t ∈ times, AnalyticAt ℝ f t
  val : Good (fun x ↦ f (T x))
  slope : Good (fun x ↦ deriv f (T x))

variable {f g : ℝ → ℝ}

theorem time_near {x : Point} {p : ℝ → Prop} (h : ∀ᶠ t in 𝓝 (T x), p t) :
    ∀ᶠ y in 𝓝 x, p (T y) := by
  have k : ContinuousAt T x := continuousAt_snd.fst
  exact k.eventually h

theorem Red.transfer (a : Red f) (e : ∀ t ∈ times, f =ᶠ[𝓝 t] g) : Red g := by
  refine ⟨fun t ht ↦ (a.an t ht).congr (e t ht),a.val.transfer ?_,a.slope.transfer ?_⟩
  · intro x hx
    exact time_near (p := fun t ↦ f t = g t) (e _ (time_mem hx))
  intro x hx
  apply time_near (p := fun t ↦ deriv f t = deriv g t)
  filter_upwards [(e _ (time_mem hx)).eventually_nhds] with t ht
  exact (show f =ᶠ[𝓝 t] g from ht).deriv_eq

theorem red_const {c : ℝ} (p : 0 ≤ c) : Red (fun _ ↦ c) := by
  refine ⟨fun _ _ ↦ analyticAt_const,ordered_const p,?_⟩
  simp only [deriv_const]
  exact ordered_const le_rfl

theorem red_time : Red (fun t ↦ t) := by
  refine ⟨fun _ _ ↦ analyticAt_id,size_ord,?_⟩
  simp only [deriv_id'']
  exact ordered_const zero_le_one

theorem Red.add (a : Red f) (b : Red g) : Red (fun t ↦ f t + g t) := by
  refine ⟨fun t ht ↦ (a.an t ht).add (b.an t ht),a.val.add b.val,
    (a.slope.add b.slope).transfer ?_⟩
  intro x hx
  filter_upwards [time_near (a.an _ (time_mem hx)).eventually_analyticAt,
    time_near (b.an _ (time_mem hx)).eventually_analyticAt] with y i j
  exact (deriv_fun_add i.differentiableAt j.differentiableAt).symm

theorem Red.mul (a : Red f) (b : Red g) : Red (fun t ↦ f t * g t) := by
  refine ⟨fun t ht ↦ (a.an t ht).mul (b.an t ht),a.val.mul b.val,
    ((a.slope.mul b.val).add (a.val.mul b.slope)).transfer ?_⟩
  intro x hx
  filter_upwards [time_near (a.an _ (time_mem hx)).eventually_analyticAt,
    time_near (b.an _ (time_mem hx)).eventually_analyticAt] with y i j
  exact (deriv_fun_mul i.differentiableAt j.differentiableAt).symm

theorem Red.inverse (a : Red f) (p : ∀ t ∈ times, 0 < 1-f t) :
    Red (fun t ↦ (1-f t)⁻¹) := by
  have v := a.val.invSub (c := 1) (fun _ hx ↦ p _ (time_mem hx))
  refine ⟨fun t ht ↦ (analyticAt_const.sub (a.an t ht)).inv (p t ht).ne',
    v,((a.slope.mul v).mul v).transfer ?_⟩
  intro x hx
  have k := a.an _ (time_mem hx)
  filter_upwards [time_near k.eventually_analyticAt,
    time_near ((continuousAt_const.sub k.continuousAt).eventually_ne (p _ (time_mem hx)).ne')]
    with y i j
  rw [deriv_fun_inv'' (i.differentiableAt.const_sub 1) j,deriv_const_sub]
  simp only [div_eq_mul_inv,← inv_pow]
  ring

/-- Nonnegative coefficients after grouping the corrections in L. -/
theorem red_L : Red chosen.L := by
  have a := red_const (show 0 ≤ chosen.ell by norm_num [ell,chosen])
  have b := red_const (show 0 ≤ chosen.m by norm_num [m,y,chosen])
  have c := red_const (show 0 ≤ chosen.i*chosen.y+chosen.o+
      (chosen.h*chosen.c*chosen.y+chosen.b*chosen.d)/chosen.x by
    norm_num [y,Weights.c,d,chosen])
  unfold L
  simp only [sq]
  exact (a.add (red_time.mul b)).add ((red_time.mul red_time).mul c)

/-- The quadratic coefficient. -/
def beta (t : ℝ) := t^2*chosen.x*chosen.L t

theorem red_beta : Red beta := by
  unfold beta
  simp only [sq]
  exact (((red_time.mul red_time).mul (red_const x_pos.le)).mul red_L)

/-- Remove the linear size term with coefficient x before forming u. -/
def loss (t : ℝ) := t*(1+t*chosen.a+t^2*(chosen.i*chosen.y+chosen.o))

theorem red_loss : Red loss := by
  have a := red_const (show 0 ≤ chosen.a by norm_num [chosen])
  have b := red_const (show 0 ≤ chosen.i*chosen.y+chosen.o by norm_num [y,chosen])
  unfold loss
  simp only [sq]
  exact red_time.mul (((red_const zero_le_one).add (red_time.mul a)).add
    ((red_time.mul red_time).mul b))

theorem red_loss_full : Red (fun t ↦ 1-chosen.U t) := by
  apply (red_loss.add (red_time.mul (red_const x_pos.le))).transfer
  intro t _
  filter_upwards with x
  unfold loss U
  ring

end
end Domino.Motif.Eight.Station
