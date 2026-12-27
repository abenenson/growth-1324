import Tests.Paper.KernelDefinitions
import Growth1324.Lower.Analytic.Turn.Graph.FrozenCrossing
import Growth1324.Lower.Analytic.Endpoint.RootIsolation

/-! # Section 5.3, Lemma 22 with (43), (eq:stationary), the curve and its first turn

The functions `θ` and `Y` and the number `y₀` are those of the library. All later statements about
the curve use these same functions. -/
namespace PaperLower
open Domino Domino.Motif
open Domino.Motif.Eight (Point kernel8 critical partialA partialS)
open Domino.Motif.Eight.Trajectory (actual)
open Set
noncomputable section

/-- The equations (43), (eq:stationary), at (s,t,a). The first one is ∂_a𝒦 + 𝗄_s = 0 and the second
one ∂_s(𝒦/𝗄_s) = 0. Both say also that the derivative exists. -/
def Stationary (s t a : ℝ) : Prop :=
  HasDerivAt (fun a' ↦ 𝒦 s t a') (-kₛ s t) a ∧ HasDerivAt (fun s' ↦ 𝒦 s' t a / kₛ s' t) 0 s

/-- All properties of y₀, τ, θ and Y in Lemma 22. -/
structure TurningCurve (y₀ τ : ℝ) (θ Y : ℝ → ℝ) : Prop where
  marker_range : 0 < y₀ ∧ y₀ < 1
  size_range : 0 < τ ∧ τ < 1/5
  continuous : ContinuousOn θ (Icc 0 y₀) ∧ ContinuousOn Y (Icc 0 y₀)
  analytic : ∀ y ∈ Ioc 0 y₀, AnalyticAt ℝ θ y ∧ AnalyticAt ℝ Y y
  start : θ 0 = 0 ∧ Y 0 = 1
  endpoint : θ y₀ = τ
  rising : ∀ y ∈ Ioo 0 y₀, 0 < deriv θ y
  flat : HasDerivAt θ 0 y₀
  stationary : ∀ y ∈ Ioc 0 y₀, Stationary y (θ y) (Y y)
  marker_digits : 0.487488133 ≤ y₀ ∧ y₀ < 0.487488134
  size_digits : 0.177079160 ≤ τ ∧ τ < 0.177079161
  value_digits : 2.547460542 ≤ Y y₀ ∧ Y y₀ < 2.547460543
  series : ∀ y ∈ Ioc 0 y₀, Summable (pairTerm (θ y) (fun _ ↦ 1) (mₛ y)) ∧ 𝓕 y (θ y) = Y y

/-- Two cleared equations of the library give the two equations of the page. -/
theorem stationary_of {s t a : ℝ} (hs : 0 < s) (ht : 0 < t)
    (d : DifferentiableAt ℝ kernel8 (s,t,a)) (e : critical kernel8 (s,t,a) = (s,0,0)) :
    Stationary s t a := by
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj (Prod.mk.inj e).2
  change Eight.chosen.x * t * (1+s) + s * partialA kernel8 (s,t,a) = 0 at e₁
  change 𝒦 s t a + s * (1+s) * partialS kernel8 (s,t,a) = 0 at e₂
  have pa : HasDerivAt (fun a' ↦ 𝒦 s t a') (partialA kernel8 (s,t,a)) a := by
    have l : HasDerivAt (fun a' : ℝ ↦ ((s,t,a') : Point)) (0,0,1) a :=
      (hasDerivAt_const a s).prodMk ((hasDerivAt_const a t).prodMk (hasDerivAt_id' a))
    exact d.hasFDerivAt.comp_hasDerivAt a l
  have ps : HasDerivAt (fun s' ↦ 𝒦 s' t a) (partialS kernel8 (s,t,a)) s := by
    have l : HasDerivAt (fun s' : ℝ ↦ ((s',t,a) : Point)) (1,0,0) s :=
      (hasDerivAt_id' s).prodMk ((hasDerivAt_const s t).prodMk (hasDerivAt_const s a))
    exact d.hasFDerivAt.comp_hasDerivAt s l
  have x : 0 < priceX := by norm_num [priceX]
  have ne : t * priceX * (1+s) ≠ 0 := by positivity
  constructor
  · refine pa.congr_deriv (mul_left_cancel₀ hs.ne' ?_)
    have k : s * kₛ s t = t * priceX * (1+s) := by
      rw [kₛ]
      field_simp
    rw [← priceX_eq] at e₁
    linear_combination e₁ + k
  · have n : HasDerivAt (fun s' : ℝ ↦ t * priceX * (1+s')) (t * priceX * 1) s :=
      ((hasDerivAt_id' s).const_add 1).const_mul _
    have q : HasDerivAt (fun s' ↦ 𝒦 s' t a * s' / (t * priceX * (1+s')))
        (((partialS kernel8 (s,t,a) * s + 𝒦 s t a * 1) * (t * priceX * (1+s)) -
          𝒦 s t a * s * (t * priceX * 1)) / (t * priceX * (1+s))^2) s :=
      (ps.mul (hasDerivAt_id' s)).div n ne
    have z : ((partialS kernel8 (s,t,a) * s + 𝒦 s t a * 1) * (t * priceX * (1+s)) -
        𝒦 s t a * s * (t * priceX * 1)) = 0 := by
      linear_combination t * priceX * e₂
    rw [z,zero_div] at q
    refine q.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s' ↦ ?_)
    exact div_div_eq_mul_div _ _ _

/-! ### The curve -/

/-- θ(y), the size weight t on the curve. -/
def θ : ℝ → ℝ := Eight.size8 actual.curve
/-- Y(y), the value a on the curve. -/
def Y : ℝ → ℝ := Eight.value8 actual.curve
/-- y₀, the first zero of θ'. -/
def y₀ : ℝ := actual.marker
/-- τ = θ(y₀). -/
def τ : ℝ := θ y₀

/-- The turn of the library is a turn of θ and Y at y₀. -/
theorem turn : Eight.Turn θ Y y₀ actual.slope := actual.cert.turn

theorem y₀_pos : 0 < y₀ := turn.pos

theorem τ_pos : 0 < τ := turn.size_pos

theorem θ_pos {y : ℝ} (hy : y ∈ Ioc 0 y₀) : 0 < θ y := by
  rcases hy.2.eq_or_lt with rfl|lt
  · exact τ_pos
  exact (turn.interior y ⟨hy.1,lt⟩).2.2.1

private theorem inside {y : ℝ} (hy : y ∈ Icc 0 y₀) : y ∈ Icc 0 Eight.Station.finish :=
  ⟨hy.1,hy.2.trans actual.cert.band.2⟩

private theorem coords {y : ℝ} (hy : y ∈ Icc 0 y₀) : actual.curve y = (y,θ y,Y y) :=
  actual.cert.track.sec.coords (inside hy)

private theorem analytic_at {y : ℝ} (hy : y ∈ Icc 0 y₀) :
    AnalyticAt ℝ θ y ∧ AnalyticAt ℝ Y y := actual.cert.track.sec.pair (inside hy)

/-- The curve stays in the region of Appendix D.2, and there no divisor is zero. -/
theorem curve_region {y : ℝ} (hy : y ∈ Icc 0 y₀) : (y,θ y,Y y) ∈ Eight.Station.rect := by
  rw [← coords hy]
  exact Eight.Station.domain_rect (actual.cert.track.box y (inside hy))

theorem kernel_smooth {x : Point} (hx : x ∈ Eight.Station.rect) :
    DifferentiableAt ℝ kernel8 x := by
  have b : x.1 ≤ 1 := hx.2.1.trans (by norm_num)
  have c : x.2.1 ≤ 1/5 := hx.2.2.1.trans (by norm_num)
  exact (Eight.kernel8_smooth b hx.1.2.1 c (Eight.Station.safe_rect.safe hx)).1.differentiableAt
    (by norm_num)

theorem curve_stationary {y : ℝ} (hy : y ∈ Ioc 0 y₀) : Stationary y (θ y) (Y y) := by
  have hy' : y ∈ Icc 0 y₀ := ⟨hy.1.le,hy.2⟩
  have e := (actual.cert.track.sec.eqn y (inside hy')).self_of_nhds
  rw [coords hy'] at e
  exact stationary_of hy.1 (θ_pos hy) (kernel_smooth (curve_region hy')) e

/-- The series 𝓕(y,θ(y)) has the sum Y(y), also at the end y₀ of the curve. -/
theorem curve_series {y : ℝ} (hy : y ∈ Ioc 0 y₀) :
    HasSum (pairTerm (θ y) (fun _ ↦ 1) (mₛ y)) (Y y) := by
  rw [hasSum_pairs,storedTerm_marker]
  rcases hy.2.eq_or_lt with rfl|lt
  · exact turn.sum_end
  exact turn.regular.physical ⟨hy.1,lt⟩

/-- Lemma 22 for the curve θ, Y with the end y₀. -/
theorem lemma22_curve : TurningCurve y₀ τ θ Y where
  marker_range := ⟨y₀_pos,(curve_region (right_mem_Icc.mpr y₀_pos.le)).2.1.trans_lt (by norm_num)⟩
  size_range := ⟨τ_pos,(curve_region (right_mem_Icc.mpr y₀_pos.le)).2.2.1.trans_lt (by norm_num)⟩
  continuous := ⟨fun _ hy ↦ (analytic_at hy).1.continuousAt.continuousWithinAt,
    fun _ hy ↦ (analytic_at hy).2.continuousAt.continuousWithinAt⟩
  analytic _ hy := analytic_at ⟨hy.1.le,hy.2⟩
  start := by
    constructor
    · change (actual.curve 0).2.1 = 0
      rw [actual.cert.start]
      rfl
    · change (actual.curve 0).2.2 = 1
      rw [actual.cert.start]
      rfl
  endpoint := rfl
  rising := actual.cert.first.1
  flat := by
    have d := (analytic_at (right_mem_Icc.mpr y₀_pos.le)).1.differentiableAt.hasDerivAt
    rwa [show deriv θ y₀ = 0 from actual.cert.first.2] at d
  stationary _ hy := curve_stationary hy
  marker_digits := by
    have a : (0.487488133 : ℝ) ≤ Eight.Station.left := by
      norm_num [Eight.Station.left,Eight.Station.center]
    have b : Eight.Station.right ≤ 0.487488134 := by
      norm_num [Eight.Station.right,Eight.Station.center]
    exact ⟨a.trans actual.cert.marker.1.le,actual.cert.marker.2.trans_le b⟩
  size_digits := by
    have a : (0.177079160 : ℝ) ≤ Eight.Station.tlo := by
      norm_num [Eight.Station.tlo,Eight.Station.center]
    have b : Eight.Station.thi < 0.177079161 := by
      norm_num [Eight.Station.thi,Eight.Station.center]
    exact ⟨a.trans actual.cert.widePoint.1.2.1,actual.cert.widePoint.2.2.1.trans_lt b⟩
  value_digits := by
    have a : (2.547460542 : ℝ) ≤ Eight.Station.zlo := by
      norm_num [Eight.Station.zlo,Eight.Station.center]
    have b : Eight.Station.zhi < 2.547460543 := by
      norm_num [Eight.Station.zhi,Eight.Station.center]
    exact ⟨a.trans actual.cert.widePoint.1.2.2,actual.cert.widePoint.2.2.2.trans_lt b⟩
  series _ hy := ⟨(curve_series hy).summable,(curve_series hy).tsum_eq⟩

/-- Lemma 22. There are numbers y₀ and τ and functions θ and Y with all these properties. -/
theorem lemma22 : ∃ (y₀ τ : ℝ) (θ Y : ℝ → ℝ), TurningCurve y₀ τ θ Y :=
  ⟨y₀,τ,θ,Y,lemma22_curve⟩

/-- info: 'PaperLower.lemma22_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lemma22_curve
/-- info: 'PaperLower.lemma22' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lemma22

end
end PaperLower
