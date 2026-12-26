module

public import Growth1324.Lower.Analytic.Turn.Station.Ordered.PartialDerivatives

/-! # Coordinates and the lift of scalar size functions -/
@[expose] public section
namespace Domino.Motif.Eight.Station
open Forest Weights Filter Topology Set
noncomputable section


/-- Marker coordinate. -/
def S : Point → ℝ := Prod.fst
/-- Size coordinate. -/
def T : Point → ℝ := fun x ↦ x.2.1
/-- Value coordinate. -/
def Y : Point → ℝ := fun x ↦ x.2.2

variable {n : ℕ} {c : ℝ}

theorem ordered_const (hc : 0 ≤ c) : Ordered n (fun _ ↦ c) := by
  have b (a : ℝ) (ha : 0 ≤ a) : Base (fun _ ↦ a) :=
    ⟨fun _ _ ↦ analyticAt_const,fun _ _ ↦ ha,fun _ _ _ _ _ ↦ le_rfl⟩
  induction n generalizing c with
  | zero => exact b c hc
  | succ n ih =>
    refine ⟨b c hc,fun i ↦ (ih (c := 0) le_rfl).transfer ?_⟩
    intro x _
    filter_upwards with y
    simp [part]

theorem ordered_linear (L : Point →L[ℝ] ℝ) (b : Base L)
    (p : 0 ≤ L (1,0,0)) (q : 0 ≤ L (0,0,1)) : Ordered n L := by
  cases n with
  | zero => exact b
  | succ n =>
    refine ⟨b,fun i ↦ ?_⟩
    have e : part i L = fun _ ↦ L (if i then (1,0,0) else (0,0,1)) := by
      funext x
      rw [part,L.hasFDerivAt.fderiv]
    rw [e]
    exact ordered_const (by cases i; exact q; exact p)

theorem marker_ord : Ordered n S := by
  let L := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  exact ordered_linear L ⟨fun _ _ ↦ L.analyticAt _,fun _ h ↦ h.1.1,fun _ _ _ _ e ↦ e.1⟩
    zero_le_one le_rfl

theorem value_ord : Ordered n Y := by
  let L := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  exact ordered_linear L ⟨fun _ _ ↦ L.analyticAt _,fun _ h ↦ zero_le_one.trans h.1.2.2,
    fun _ _ _ _ e ↦ e.2.2⟩ le_rfl zero_le_one

theorem size_ord : Ordered n T := by
  let L := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  exact ordered_linear L ⟨fun _ _ ↦ L.analyticAt _,fun _ h ↦ h.1.2.1,
    fun _ _ _ _ e ↦ e.2.1⟩ le_rfl le_rfl

/-- An analytic, nonnegative, monotone size function on `[0, 9/50]` lifts to every order. -/
theorem size_lift {f : ℝ → ℝ} (a : ∀ t ∈ Icc (0:ℝ) (9/50), AnalyticAt ℝ f t)
    (b : ∀ t ∈ Icc (0:ℝ) (9/50), 0 ≤ f t) (m : MonotoneOn f (Icc 0 (9/50))) :
    Ordered n (fun x ↦ f (T x)) := by
  have sub (x : Point) (hx : x ∈ rect) : T x ∈ Icc 0 (9/50) := ⟨hx.1.2.1,hx.2.2.1⟩
  let L := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have base : Base (fun x ↦ f (T x)) :=
    ⟨fun x hx ↦ (a _ (sub x hx)).comp (L.analyticAt x),fun x hx ↦ b _ (sub x hx),
      fun x hx y hy le ↦ m (sub x hx) (sub y hy) le.2.1⟩
  cases n with
  | zero => exact base
  | succ n =>
    refine ⟨base,fun i ↦ (ordered_const (n := n) (c := 0) le_rfl).transfer ?_⟩
    intro x hx
    have co : ContinuousAt T x := L.continuous.continuousAt
    filter_upwards [co.eventually (a _ (sub x hx)).eventually_analyticAt]
      with y hy
    change AnalyticAt ℝ f (T y) at hy
    have d : fderiv ℝ (fun v ↦ f (T v)) y = (fderiv ℝ f (T y)).comp L :=
      (hy.differentiableAt.hasFDerivAt.comp y L.hasFDerivAt).fderiv
    rw [part,d,ContinuousLinearMap.comp_apply]
    have e : L (if i then (1,0,0) else (0,0,1)) = 0 := by cases i <;> rfl
    rw [e,map_zero]

end
end Domino.Motif.Eight.Station
