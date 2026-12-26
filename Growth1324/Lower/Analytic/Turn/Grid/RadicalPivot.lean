module

public import Growth1324.Lower.Analytic.Turn.Grid.KernelCutDerivatives

/-! # The positive radical pivot and the three scalar time derivatives -/
@[expose] public section
namespace Domino.Motif.Eight.Short
open Station Filter Topology
noncomputable section
set_option maxHeartbeats 500000

def n := chosen.i*chosen.y+chosen.o
def n₂ := n+(chosen.h*chosen.c*chosen.y+chosen.b*chosen.d)/chosen.x

def dL (t : ℝ) := chosen.m+2*t*n₂
def dU (t : ℝ) := -(1+chosen.x+2*t*chosen.a+3*(t*t)*n)
def dBeta (t : ℝ) := chosen.x*t*(2*chosen.L t+t*dL t)
def rho (t : ℝ) := Real.sqrt (disc t)
def w (t : ℝ) := 1+t*chosen.x*v t
def dv (t : ℝ) := v t*(dBeta t*v t-dU t)/rho t
def du (t : ℝ) := (dv t-chosen.x*v t*v t)/(w t*w t)
def dk (t : ℝ) := (chosen.L t+t*dL t)*v t+t*chosen.L t*dv t

theorem L_deriv (t : ℝ) : HasDerivAt chosen.L (dL t) t := by
  have h := hasDerivAt_id' t
  convert ((hasDerivAt_const t chosen.ell).add (h.mul_const chosen.m)).add
    ((h.pow 2).mul_const n₂) using 1
  · rfl
  unfold dL
  norm_num

theorem U_deriv (t : ℝ) : HasDerivAt chosen.U (dU t) t := by
  have h := hasDerivAt_id' t
  have p := ((hasDerivAt_const t (1+chosen.x)).add (h.mul_const chosen.a)).add
    ((h.pow 2).mul_const n)
  convert (h.mul p).const_sub 1 using 1
  · rfl
  unfold dU
  norm_num
  ring

theorem beta_deriv (t : ℝ) : HasDerivAt beta (dBeta t) t := by
  have h := hasDerivAt_id' t
  convert (((h.pow 2).mul_const chosen.x).mul (L_deriv t)) using 1
  · rfl
  unfold dBeta
  norm_num
  ring

variable {t : ℝ}

theorem redPositive (h : t ∈ times) :
    0 < disc t ∧ 0 < rho t ∧ 0 < chosen.U t + rho t ∧ 0 < w t := by
  obtain ⟨a,b⟩ := (radical_near h).self_of_nhds
  have c : 0 < rho t := Real.sqrt_pos.mpr b
  exact ⟨b,c,add_pos a c,add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg (mul_nonneg h.1 x_pos.le) (red_bounds h).1.le)⟩

theorem pivot (h : t ∈ times) : chosen.U t - 2*beta t*v t = rho t := by
  have p := (redPositive h).2.2.1
  have sq : rho t ^ 2 = disc t := Real.sq_sqrt (redPositive h).1.le
  have e : disc t = chosen.U t ^ 2 - 4*beta t := by unfold disc beta; ring
  change chosen.U t - 2*beta t*(2/(chosen.U t + rho t)) = rho t
  field_simp
  linarith only [sq,e]

/-- Differentiate the identity on a neighborhood before solving for the derivative. -/
theorem v_deriv (h : t ∈ times) : HasDerivAt v (dv t) t := by
  have a := (root_an h).differentiableAt.hasDerivAt
  have left := (hasDerivAt_const t (1:ℝ)).add (((beta_deriv t).mul a).mul a)
  have right := (U_deriv t).mul a
  have e := left.unique (right.congr_of_eventuallyEq ((redGerm8 h).mono fun _ he ↦ he.1))
  change 0 + ((dBeta t*v t + beta t*deriv v t)*v t + beta t*v t*deriv v t) =
    dU t*v t + chosen.U t*deriv v t at e
  have s : deriv v t = dv t := by
    rw [dv,eq_div_iff (redPositive h).2.1.ne',← pivot h]
    linarith only [e]
  rw [← s]
  exact a

theorem u_deriv (h : t ∈ times) : HasDerivAt u (du t) t := by
  have a := v_deriv h
  have b := (hasDerivAt_const t (1:ℝ)).add (((hasDerivAt_id' t).mul_const chosen.x).mul a)
  have c : 1+t*chosen.x*v t ≠ 0 := (redPositive h).2.2.2.ne'
  convert a.div b c using 1
  · rfl
  unfold du w
  simp only [Pi.add_apply,Pi.mul_apply]
  ring

theorem k_deriv (h : t ∈ times) : HasDerivAt k (dk t) t := by
  convert ((hasDerivAt_id' t).mul (L_deriv t)).mul (v_deriv h) using 1
  · rfl
  unfold dk
  simp only [Pi.mul_apply,one_mul]

def redCut (s t : ℝ) :=
  let g := 1-k t*s
  (u t+t*du t+t*u t*dk t*s/g)/g

def explicitK (x : Point) :=
  evaluate (S x) (T x) (Y x) (pureValue (S x) (T x)) (redCut (S x) (T x))

variable {x : Point}
/-- On `rect`, substituting the explicit time derivatives of `u` and `k` recovers the marked cut. -/
theorem redCut_eq (h : x ∈ rect) :
    cutValue (S x) (T x) = redCut (S x) (T x) := by
  have p := time_mem h
  rw [cut_eq h,cut,(u_deriv p).deriv,(k_deriv p).deriv,redCut]
/-- At every point of `region`, the original kernel agrees with the explicit formula on a neighborhood. -/
theorem explicitGerm (h : x ∈ region) : kernel8 =ᶠ[𝓝 x] explicitK := by
  filter_upwards [region_open.mem_nhds h] with y hy
  rw [kernel_eq,shortK,redCut_eq (region_rect hy),explicitK]

theorem explicitSlots (h : x ∈ region) (i j : Bool) :
    part j (part i kernel8) =ᶠ[𝓝 x] part j (part i explicitK) := by
  exact Pilot.part_congr j (Pilot.part_congr i (explicitGerm h))

end
end Domino.Motif.Eight.Short
