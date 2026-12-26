module

public import Growth1324.Lower.Analytic.Turn.Grid.KernelRecovery

/-! # Full neighborhoods for the cut and both ordered spatial derivatives -/
@[expose] public section
namespace Domino.Motif.Eight.Short
open Station Filter Topology
noncomputable section
set_option maxHeartbeats 500000

open Set

/-- Product of three open intervals, including independent variations in size. -/
def region : Set Point :=
  Ioo (12/25) (1/2) ×ˢ (Ioo (17/100) (9/50) ×ˢ Ioo (5/2) (13/5))

theorem region_open : IsOpen region := by
  exact isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)

theorem region_rect : region ⊆ rect := by
  rintro x ⟨⟨a,b⟩,⟨c,d⟩,e,f⟩
  exact ⟨⟨le_trans (by norm_num) a.le,le_trans (by norm_num) c.le,
    le_trans (by norm_num) e.le⟩,b.le,d.le,f.le⟩

theorem wide_region : wide ⊆ region := by
  intro x h
  have m : 12/25 < left ∧ finish < 1/2 ∧ 17/100 < tlo ∧ thi < 9/50 ∧
      5/2 < zlo ∧ zhi < 13/5 := by
    norm_num [left,finish,tlo,thi,zlo,zhi,Station.center]
  obtain ⟨a,b,c,d,e,f⟩ := m
  exact ⟨⟨a.trans_le h.1.1,h.2.1.trans_lt b⟩,⟨c.trans_le h.1.2.1,h.2.2.1.trans_lt d⟩,
    e.trans_le h.1.2.2,h.2.2.2.trans_lt f⟩

theorem fourPoints : wideLo ∈ region ∧ wideHi ∈ region ∧
    seedLo ∈ region ∧ seedHi ∈ region := by
  exact ⟨wide_region wideEnds.1,wide_region wideEnds.2,
    wide_region (seed_wide seedEnds.1),wide_region (seed_wide seedEnds.2)⟩

variable {x : Point}

def cut (s t : ℝ) :=
  let g := 1-k t*s
  (u t+t*deriv u t+t*u t*deriv k t*s/g)/g

theorem cut_eq (h : x ∈ rect) :
    cutValue (S x) (T x) = cut (S x) (T x) := by
  have a := (red_u.an _ (time_mem h)).differentiableAt
  have b := (red_k.an _ (time_mem h)).differentiableAt
  have g := (gap_pos x h).ne'
  rw [cut_formula a b g]
  unfold pureValue cut
  field_simp
  ring

def kernel (x : Point) := evaluate (S x) (T x) (Y x) (pureValue (S x) (T x)) (cut (S x) (T x))

theorem guarded (h : x ∈ region) :
    ∀ᶠ y in 𝓝 x, safeAt (S y) (T y) (Y y) ∧ 0 < 1-k (T y)*S y ∧
      cutValue (S y) (T y) = cut (S y) (T y) ∧ kernel8 y = kernel y := by
  filter_upwards [region_open.mem_nhds h] with y hy
  have r := region_rect hy
  refine ⟨safe_rect.safe r,gap_pos _ r,cut_eq r,?_⟩
  rw [kernel_eq,shortK,cut_eq r,kernel]

theorem germ (h : x ∈ region) : kernel8 =ᶠ[𝓝 x] kernel := by
  filter_upwards [guarded h] with y hy using hy.2.2.2

theorem orderedGerm (h : x ∈ region) (i j : Bool) :
    part j (part i kernel8) =ᶠ[𝓝 x] part j (part i kernel) := by
  exact Pilot.part_congr j (Pilot.part_congr i (germ h))

theorem bothOrders (h : x ∈ region) :
    part false (part true kernel8) x = part false (part true kernel) x ∧
    part true (part false kernel8) x = part true (part false kernel) x := by
  exact ⟨(orderedGerm h true false).eq_of_nhds,(orderedGerm h false true).eq_of_nhds⟩

/-- Spatial derivatives of a function of time vanish locally. Its time dependence is unrestricted apart from analyticity. -/
theorem spatialZero {g : ℝ → ℝ} (a : AnalyticAt ℝ g (T x)) (i : Bool) :
    part i (fun y ↦ g (T y)) =ᶠ[𝓝 x] fun _ ↦ 0 := by
  filter_upwards [time_near a.eventually_analyticAt] with y hy
  have d : fderiv ℝ (fun w ↦ g (T w)) y = (fderiv ℝ g (T y)).comp dt' :=
    (hy.differentiableAt.hasFDerivAt.comp y dt'.hasFDerivAt).fderiv
  rw [part,d,ContinuousLinearMap.comp_apply]
  have e : dt' (if i then (1,0,0) else (0,0,1)) = 0 := by cases i <;> rfl
  rw [e,map_zero]

theorem spatialSlots {g : ℝ → ℝ} (a : AnalyticAt ℝ g (T x)) (i j : Bool) :
    (part i (fun y ↦ g (T y)) =ᶠ[𝓝 x] fun _ ↦ 0) ∧
    (part j (part i (fun y ↦ g (T y))) =ᶠ[𝓝 x] fun _ ↦ 0) := by
  refine ⟨spatialZero a i,(Pilot.part_congr j (spatialZero a i)).trans ?_⟩
  filter_upwards with y
  simp [part]

theorem redAnalytic (h : x ∈ rect) :
    AnalyticAt ℝ u (T x) ∧ AnalyticAt ℝ k (T x) ∧
    AnalyticAt ℝ (deriv u) (T x) ∧ AnalyticAt ℝ (deriv k) (T x) := by
  have a := red_u.an _ (time_mem h)
  have b := red_k.an _ (time_mem h)
  exact ⟨a,b,a.deriv,b.deriv⟩

theorem orderedShort (x : Point) (i j : Bool) :
    part j (part i kernel8) =ᶠ[𝓝 x] part j (part i shortK) := by
  exact Pilot.part_congr j (Pilot.part_congr i (shortGerm x))

/-- Zero spatial slots do not turn the time projection into a constant germ. -/
theorem varying (x : Point) : ¬ (T =ᶠ[𝓝 x] fun _ ↦ T x) := by
  intro h
  have e := h.fderiv_eq (𝕜 := ℝ)
  have a : fderiv ℝ T x = dt' := dt'.hasFDerivAt.fderiv
  rw [a,fderiv_fun_const] at e
  have bad : (1:ℝ) = 0 := DFunLike.congr_fun e (0,1,0)
  exact one_ne_zero bad

end
end Domino.Motif.Eight.Short
