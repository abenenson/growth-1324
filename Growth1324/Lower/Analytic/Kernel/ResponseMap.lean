module

public import Growth1324.Lower.Analytic.Kernel.KernelVariation

/-! # A differentiable response map on the branch and six direct sums -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section


abbrev Packed := Point × Point
abbrev Data8 := Point × Packed

def pack (P : Six) : Packed := ((P.empty,P.single,P.val),(P.l,P.tree,P.ll))

def unpack (u : Packed) : Six := ⟨u.1.1,u.1.2.1,u.1.2.2,u.2.1,u.2.2.1,u.2.2.2⟩

def tilt (x : Data8) :=
  let s := x.1.1
  let t := x.1.2.1
  let a := x.1.2.2
  let Z := lastSix s t
  let C := wholeSix s t
  let B := (unpack x.2).scale t⁻¹
  kick s t (u t) a Z C B (emptyShift t (u t) Z C B)

/-- The second direction of the two-dimensional variation, normalized
by the coefficient of the unmarked sum. -/
def responseMap (x : Data8) :=
  fderiv ℝ (tilt x) 0 (0,1) / chosen.cs x.1.1 x.1.2.1

theorem offset_zero (C B : Six) : offset C B 0 = C := by
  simp [offset,Six.plus,Six.scale]

theorem tilt_axis (x : Data8) (r : ℝ) :
    tilt x (r,0) = kernel8 (x.1.1,x.1.2.1,x.1.2.2+r) := by
  simp only [tilt,kick,kernel8,zero_mul,add_zero,offset_zero]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E} {t e : E → ℝ}

theorem shift_smooth {Z C B : E → Six} (ht : ContDiffAt ℝ 2 t z) (he : ContDiffAt ℝ 2 e z)
    (l : SmoothSix z Z) (w : SmoothSix z C) (b : SmoothSix z B) {v : ℝ}
    (safe : Safe (t z) (e z) v (Z z) (C z)) :
    ContDiffAt ℝ 2 (fun y ↦ emptyShift (t y) (e y) (Z y) (C y) (B y)) z := by
  have q := simpleQ_smooth ht he l.empty w.empty safe.1
  exact ((ht.mul he).mul (ht.mul b.empty)).div (coupled_smooth ht he q l.empty) safe.2.2.1

theorem smooth_pack {P : E → Packed} (h : ContDiffAt ℝ 2 P z) :
    SmoothSix z (fun y ↦ unpack (P y)) := by
  exact ⟨h.fst.fst,h.fst.snd.fst,h.fst.snd.snd,h.snd.fst,h.snd.snd.fst,h.snd.snd.snd⟩

variable {x : Data8}

theorem tilt_smooth (sm : x.1.1 ≤ 1) (lo : 0 < x.1.2.1) (hi : x.1.2.1 ≤ 1/5)
    (safe : safeAt x.1.1 x.1.2.1 x.1.2.2) :
    ContDiffAt ℝ 2 (Function.uncurry tilt) (x,0) := by
  have h : ContDiffAt ℝ 3 (fun y : Data8 × ℝ × ℝ ↦ y.1.1) (x,0) := contDiffAt_fst.fst
  have s := h.fst
  have t := h.snd.fst
  have h' : ContDiffAt ℝ 2 (fun y : Data8 × ℝ × ℝ ↦ y.1.1) (x,0) :=
    h.of_le (by norm_num)
  have v := h'.snd.fst
  have r : ContDiffAt ℝ 2 (fun y : Data8 × ℝ × ℝ ↦ y.2) (x,0) := contDiffAt_snd
  have b := (smooth_pack (P := fun y : Data8 × ℝ × ℝ ↦ y.1.2)
    contDiffAt_fst.snd).scale (v.inv lo.ne')
  obtain ⟨l,w⟩ := source_smooth s t sm lo.le hi
  have e : ContDiffAt ℝ 2 (fun y : Data8 × ℝ × ℝ ↦ u y.1.1.2.1) (x,0) :=
    (u_smooth t lo.le hi).of_le (by norm_num)
  have j := shift_smooth (v := x.1.2.2) v e l w b safe
  have a := h'.snd.snd.add r.fst
  have k := recovered_smooth v (e.add (r.snd.mul j)) a l (w.plus (b.scale r.snd))
    (by change Safe _ (_+0*_) (_+0) _ (offset _ _ 0)
        rw [zero_mul,add_zero,add_zero,offset_zero]
        exact safe)
  have m : ContDiffAt ℝ 2 (fun y : Data8 × ℝ × ℝ ↦ chosen.H y.1.1.1 y.1.1.2.1) (x,0) := by
    unfold H dl dt dll leafExtra treeExtra twoExtra
    fun_prop
  exact (k.1.linear h'.fst v).sub (m.mul a)
/-- For `0 < s ≤ 1`, `0 < t ≤ 1/5` and `safeAt s t a`, the response is continuously differentiable in the branch coordinates and the six sources. -/
theorem response_smooth (hs : 0 < x.1.1) (sm : x.1.1 ≤ 1) (lo : 0 < x.1.2.1)
    (hi : x.1.2.1 ≤ 1/5) (safe : safeAt x.1.1 x.1.2.1 x.1.2.2) :
    ContDiffAt ℝ 1 responseMap x := by
  have k : ContDiffAt ℝ 1 (fun y ↦ fderiv ℝ (tilt y) 0) x :=
    ContDiffAt.fderiv (f := tilt) (g := fun _ ↦ 0) (tilt_smooth sm lo hi safe)
      contDiffAt_const (by norm_num)
  have p : 0 < chosen.cs x.1.1 x.1.2.1 :=
    mul_pos (mul_pos x_pos lo) (by positivity)
  refine (k.clm_apply contDiffAt_const).div ?_ p.ne'
  have n := hs.ne'
  unfold cs
  fun_prop

theorem tilt_partial (sm : x.1.1 ≤ 1) (lo : 0 < x.1.2.1)
    (hi : x.1.2.1 ≤ 1/5) (safe : safeAt x.1.1 x.1.2.1 x.1.2.2)
    (h : DifferentiableAt ℝ (tilt x) 0) :
    fderiv ℝ (tilt x) 0 (1,0) = partialA kernel8 x.1 := by
  have i := hasDerivAt_id' (0 : ℝ)
  have a := h.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (i.prodMk (hasDerivAt_const 0 (0 : ℝ))) rfl
  have b := (kernel8_smooth (x := x.1) sm lo.le hi safe).1.differentiableAt (by norm_num)
  have d := b.hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_const 0 x.1.1).prodMk
      ((hasDerivAt_const 0 x.1.2.1).prodMk (i.const_add x.1.2.2))) (by simp)
  exact a.unique (d.congr_of_eventuallyEq (Eventually.of_forall (tilt_axis x)))

/-- Cancellation of the unknown marked value by the first stationary equation. -/
theorem tilt_cancel (hs : 0 < x.1.1) (sm : x.1.1 ≤ 1) (lo : 0 < x.1.2.1)
    (hi : x.1.2.1 ≤ 1/5) (safe : safeAt x.1.1 x.1.2.1 x.1.2.2)
    (stationary : firstEq kernel8 x.1 = 0) {v b : ℝ}
    (total : HasDerivAt (fun r ↦ tilt x (r*v,r))
      (chosen.cs x.1.1 x.1.2.1 * (b-v)) 0) : responseMap x = b := by
  have k := (tilt_smooth sm lo hi safe).comp (0 : ℝ × ℝ)
    (contDiffAt_const.prodMk contDiffAt_id)
  have h : DifferentiableAt ℝ (tilt x) 0 := k.differentiableAt (by norm_num)
  have i := hasDerivAt_id' (0 : ℝ)
  have d := h.hasFDerivAt.comp_hasDerivAt_of_eq 0 ((i.mul_const v).prodMk i) (by simp; rfl)
  have e := total.unique d
  have p : (v,1) = v • ((1,0) : ℝ × ℝ) + (0,1) := by ext <;> simp
  rw [one_mul,p,map_add,map_smul,smul_eq_mul,tilt_partial sm lo hi safe h] at e
  have z : 0 < chosen.cs x.1.1 x.1.2.1 := mul_pos (mul_pos x_pos lo) (by positivity)
  have a : chosen.cs x.1.1 x.1.2.1 + partialA kernel8 x.1 = 0 := by
    apply mul_left_cancel₀ hs.ne'
    unfold cs
    field_simp
    unfold firstEq at stationary
    linear_combination stationary
  rw [responseMap, div_eq_iff z.ne']
  linear_combination -e - v*a

end
end Domino.Motif.Eight
