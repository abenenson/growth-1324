module

public import Growth1324.Lower.Analytic.Reference.RedConvergence

/-! # Cancellation at the small root for the pure red series -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Real
noncomputable section

def disc (t : ℝ) := chosen.U t ^ 2 - 4 * t^2 * chosen.x * chosen.L t
def v (t : ℝ) := 2 / (chosen.U t + √(disc t))
def p (t : ℝ) := t * chosen.x * v t
def k (t : ℝ) := t * chosen.L t * v t
def u (t : ℝ) := v t / (1+p t)
def red (t s : ℝ) := (chosen.run s t (start nil)).val

variable {t s : ℝ}

theorem bounds (ht : 0 ≤ t) (ht' : t ≤ 1/5) :
    3/5 < chosen.U t ∧ 0 < chosen.L t ∧ chosen.L t ≤ 1 := by
  have h2 : t^2 ≤ 1/25 := by nlinarith
  have h3 : t^3 ≤ 1/125 := by nlinarith [mul_le_mul_of_nonneg_left h2 ht]
  norm_num [U,L,m,ell,y,c,d,chosen]
  refine ⟨?_,?_,?_⟩ <;> linarith [sq_nonneg t]

theorem disc_pos (ht : 0 ≤ t) (ht' : t ≤ 1/5) : 0 < disc t := by
  obtain ⟨hu,_,hl⟩ := bounds ht ht'
  have hx : chosen.x ≤ 1 := by norm_num [chosen]
  have h : 4*t^2*chosen.x*chosen.L t ≤ 4*t^2 :=
    calc
      _ ≤ 4*t^2*chosen.x*1 := mul_le_mul_of_nonneg_left hl
        (mul_nonneg (by positivity) x_pos.le)
      _ ≤ _ := by rw [mul_one]; exact mul_le_of_le_one_right (by positivity) hx
  unfold disc
  nlinarith

theorem v_bounds (ht : 0 ≤ t) (ht' : t ≤ 1/5) : 0 < v t ∧ v t < 4 := by
  have hb := (bounds ht ht').1
  have hh : 3/5 < chosen.U t + √(disc t) := hb.trans_le (le_add_of_nonneg_right (sqrt_nonneg _))
  have hp : 0 < chosen.U t + √(disc t) := by linarith
  rw [v]
  exact ⟨by positivity,(div_lt_iff₀ hp).mpr (by linarith)⟩

theorem p_bounds (ht : 0 < t) (ht' : t ≤ 1/5) : 0 < p t ∧ p t < 1 := by
  obtain ⟨hv,hv'⟩ := v_bounds ht.le ht'
  have hx := x_pos
  have h : t * chosen.x ≤ 1/5 :=
    (mul_le_of_le_one_right ht.le (by norm_num [chosen] : chosen.x ≤ 1)).trans ht'
  unfold p
  exact ⟨by positivity,by nlinarith⟩

theorem k_bound (ht : 0 ≤ t) (ht' : t ≤ 1/5) (hs : s ≤ 1) : 0 < 1-k t*s := by
  obtain ⟨hv,hv'⟩ := v_bounds ht ht'
  obtain ⟨_,hl,hl'⟩ := bounds ht ht'
  have h : t*chosen.L t ≤ 1/5 := (mul_le_of_le_one_right ht hl').trans ht'
  have hk : 0 ≤ k t := by unfold k; positivity
  have hk' : k t < 1 := by unfold k; nlinarith
  nlinarith

theorem quadratic (ht : 0 ≤ t) (ht' : t ≤ 1/5) :
    1 + t^2*chosen.x*chosen.L t * v t ^ 2 = chosen.U t * v t := by
  have e := Real.sq_sqrt (disc_pos ht ht').le
  have h := (bounds ht ht').1
  have hp : 0 < chosen.U t + √(disc t) := by linarith [sqrt_nonneg (disc t)]
  unfold v
  field_simp
  have hd : disc t = chosen.U t ^ 2 - 4*t^2*chosen.x*chosen.L t := rfl
  linarith only [e,hd]

theorem factor (ht : 0 ≤ t) (ht' : t ≤ 1/5) (hs : s ≠ 0) :
    s * (chosen.H s t - chosen.cs s t) * v t = (s-p t)*(1-k t*s) := by
  rw [denominator _ _ _ hs]
  unfold p k
  linarith only [congrArg (s * ·) (quadratic ht ht')]

theorem cancel (ht : 0 < t) (ht' : t ≤ 1/5) {F : Input} (hf : Positive F) :
    (chosen.run 0 t F).val = chosen.J (p t) t (chosen.initial (p t) F) * u t := by
  obtain ⟨hp,hp'⟩ := p_bounds ht ht'
  have hv := (v_bounds ht.le ht').1
  have eq := factor ht.le ht' hp.ne'
  rw [sub_self,zero_mul] at eq
  have zero := (mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right hv.ne')).resolve_left hp.ne'
  have hr := run_value ht.le ht' hf hp hp'.le
  rw [zero,zero_mul] at hr
  have hb : chosen.cs (p t) t * u t = 1 := by
    unfold cs u
    field_simp
    unfold p
    ring
  rw [sub_eq_zero.mp hr.symm,mul_right_comm,hb,one_mul]

theorem pure_start (s t : ℝ) :
    chosen.J s t (chosen.initial s (start nil)) = 1 := by
  simp [J,initial,start,marker,strip]

theorem unmarked (ht : 0 < t) (ht' : t ≤ 1/5) : red t 0 = u t := by
  rw [red,cancel ht ht' (start_pos nil),pure_start,one_mul]

theorem marked (ht : 0 < t) (ht' : t ≤ 1/5) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hne : s ≠ p t) : red t s = u t / (1-k t*s) := by
  rcases hs.eq_or_lt with e|h
  · subst s
    simp [unmarked ht ht']
  have r := run_value ht.le ht' (start_pos nil) h hs'
  rw [pure_start] at r
  change _ * red t s = 1-chosen.cs s t * red t 0 at r
  rw [unmarked ht ht'] at r
  have hp := (p_bounds ht ht').1
  have aux : u t * (1+p t) = v t := div_mul_cancel₀ _ (by positivity)
  have hh : (1-chosen.cs s t*u t)*s*v t = (s-p t)*u t := by
    rw [cs]
    field_simp
    unfold p at aux ⊢
    linarith only [congrArg (s * ·) aux]
  rw [eq_div_iff (k_bound ht.le ht' hs').ne']
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  calc
    _ = s * (chosen.H s t - chosen.cs s t)*v t*red t s := by
      rw [factor ht.le ht' h.ne']
      ring
    _ = (chosen.H s t - chosen.cs s t)*red t s*s*v t := by ring
    _ = _ := by rw [r,hh]

theorem mono (ht : 0 ≤ t) (ht' : t ≤ 1/5) {r : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s)
    (hs : s ≤ 1) : red t r ≤ red t s := by
  apply (converges ht ht' (start_pos nil) hr (hrs.trans hs)).tsum_le_tsum _
    (converges ht ht' (start_pos nil) (hr.trans hrs) hs)
  intro n
  have h := levels ht (start_pos nil) n (chosen.marker s - chosen.marker r) (fun a ↦ by
    rw [Pi.sub_apply]
    apply sub_nonneg.mpr
    induction a with
    | nil => exact le_rfl
    | node b f _ ih =>
      have h : chosen.factor r b ≤ chosen.factor s b :=
        add_le_add_right (mul_le_mul_of_nonneg_left hrs (slope b).le) _
      rw [marker,marker]
      exact mul_le_mul h ih (marker_bounds hr (hrs.trans hs) f).1
        (add_nonneg zero_le_one (mul_nonneg (slope b).le (hr.trans hrs))))
  rw [map_sub] at h
  exact sub_nonneg.mp h

open Filter Topology

theorem pure_red (ht : 0 < t) (ht' : t ≤ 1/5) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    red t s = u t / (1-k t*s) := by
  by_cases e : s = p t
  · subst s
    obtain ⟨hp,hp'⟩ := p_bounds ht ht'
    have hk := (k_bound ht.le ht' hp'.le).ne'
    have c : ContinuousAt (fun a ↦ u t / (1-k t*a)) (p t) :=
      continuousAt_const.div (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) hk
    apply le_antisymm
    · refine le_of_tendsto_of_tendsto tendsto_const_nhds
        (c.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (p t)))) ?_
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp')] with a ha h1
      change p t < a at ha
      change a < 1 at h1
      rw [← marked ht ht' (hp.trans ha).le h1.le ha.ne']
      exact mono ht.le ht' hp.le ha.le h1.le
    refine le_of_tendsto_of_tendsto
      (c.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (p t)))) tendsto_const_nhds ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hp)] with a ha h0
    change a < p t at ha
    change 0 < a at h0
    rw [← marked ht ht' h0.le (ha.trans hp').le ha.ne]
    exact mono ht.le ht' h0.le ha.le hp'.le
  exact marked ht ht' hs hs' e

end
end Domino.Motif.Eight
