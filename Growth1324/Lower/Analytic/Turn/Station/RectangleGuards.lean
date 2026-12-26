module

public import Growth1324.Lower.Analytic.Turn.Station.PositiveSources

/-! # Uniform guards on the closed continuation rectangle -/
@[expose] public section
namespace Domino.Motif.Eight.Station
open Forest Weights Filter Topology Set
noncomputable section


variable {x : Point} {t : ℝ}

theorem time_mem (h : x ∈ rect) : T x ∈ Icc 0 (9/50) := by
  exact ⟨h.1.2.1,h.2.2.1⟩

theorem time_hi (h : t ∈ Icc (0:ℝ) (9/50)) : t ≤ 1/5 := by
  exact h.2.trans (by norm_num)

/-- This estimate is also valid at the zero-size face. -/
theorem red_bounds (h : t ∈ Icc (0:ℝ) (9/50)) :
    0 < v t ∧ v t < 2 ∧ 0 < u t ∧ u t < 2 := by
  obtain ⟨a,_,b⟩ := bounds h.1 (time_hi h)
  have l : 3/5 < chosen.U t := a
  have bnd := mul_le_mul_of_nonneg_left b
    (show 0 ≤ 4*t^2*chosen.x from mul_nonneg (by positivity) x_pos.le)
  have j : 1/4 < disc t := by
    unfold disc
    have e := pow_le_pow_left₀ h.1 h.2 2
    have q := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/5) l.le 2
    norm_num [chosen] at bnd q ⊢
    linarith only [e,q,bnd]
  have sq := Real.sq_sqrt (disc_pos h.1 (time_hi h)).le
  have s : 1/2 < Real.sqrt (disc t) := by
    by_contra! e
    linarith only [j,sq,pow_le_pow_left₀ (Real.sqrt_nonneg _) e 2]
  have vp := (v_bounds h.1 (time_hi h)).1
  have hi : v t < 2 := by
    rw [v,div_lt_iff₀ (show 0 < chosen.U t + Real.sqrt (disc t) by linarith)]
    linarith
  have p0 : 0 ≤ p t := mul_nonneg (mul_nonneg h.1 x_pos.le) vp.le
  exact ⟨vp,hi,div_pos vp (by linarith : 0 < 1+p t),
    (div_le_self vp.le (by linarith : 1 ≤ 1+p t)).trans_lt hi⟩

theorem empty_parts (x : Point) :
    B x = chosen.j + T x*chosen.e*chosen.y +
      (T x)^2*(chosen.h*chosen.c*chosen.y+chosen.b*chosen.d) ∧
    (C x).empty = chosen.a + T x*(chosen.i*chosen.y+chosen.o) := by
  simp only [B,Z,C,lastSix,wholeSix,leafSix,twigSix,twoSix,oneSix,pureSix,restore,
    unitSix,Six.plus,Six.cat,Six.withStart,Six.scale]
  constructor <;> ring

theorem empty_bounds (h : x ∈ rect) : B x ≤ 0 ∧ (C x).empty ≤ 3/10 := by
  rw [(empty_parts x).1,(empty_parts x).2]
  norm_num [chosen,Weights.c,d,y]
  constructor <;> linarith only [(time_mem h).1,(time_mem h).2,sq_nonneg (T x)]

theorem simple_lower (h : x ∈ rect) {r : ℝ} (hr : r ≤ 13/5) :
    0 < simpleDen (T x) r := by
  have e := mul_le_mul_of_nonneg_left hr (time_mem h).1
  norm_num [simpleDen,chosen]
  linarith only [e,(time_mem h).2]

theorem empty_upper (h : x ∈ rect) : Q x < 145/100 := by
  have t := time_mem h
  obtain ⟨_,_,a,b⟩ := red_bounds t
  have d : 73/100 < simpleDen (T x) (U0 x) := by
    norm_num [simpleDen,U0,chosen]
    linarith only [mul_le_mul_of_nonneg_left b.le t.1,t.2]
  change (1+T x*(U0 x*B x+(C x).empty)) / simpleDen (T x) (U0 x) < _
  rw [div_lt_iff₀ (lt_trans (by norm_num) d)]
  have j : U0 x*B x+(C x).empty ≤ 3/10 :=
    (add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos a.le (empty_bounds h).1)).trans
      (empty_bounds h).2
  linarith only [d,mul_le_mul_of_nonneg_left j t.1,t.2]

theorem coupled_eq (t r q z : ℝ) :
    coupledDen t r q z = 1-t*q-t*r*(chosen.x+t*z) := by
  unfold coupledDen simpleDen
  ring

theorem coupled_lower (h : x ∈ rect) {r : ℝ} (lo : 0 ≤ r) (hi : r ≤ 13/5) :
    0 < coupledDen (T x) r (Q x) (B x) := by
  have t := time_mem h
  have j := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg t.1 lo)
    (mul_nonpos_of_nonneg_of_nonpos t.1 (empty_bounds h).1)
  rw [coupled_eq]
  norm_num [chosen]
  linarith only [j,mul_le_mul_of_nonneg_left hi t.1,
    mul_le_mul_of_nonneg_left (empty_upper h).le t.1,t.2]

/-- No interval witnesses are needed for the five fundamental guards. -/
theorem safe_rect : Guards := by
  have u (x : Point) (h : x ∈ rect) : 0 ≤ U0 x ∧ U0 x ≤ 13/5 := by
    obtain ⟨_,_,a,b⟩ := red_bounds (time_mem h)
    exact ⟨a.le,b.le.trans (by norm_num)⟩
  refine ⟨fun x h ↦ simple_lower h (u x h).2,fun _ h ↦ simple_lower h h.2.2.2,?_,
    fun x h ↦ coupled_lower h (u x h).1 (u x h).2,
    fun _ h ↦ coupled_lower h (zero_le_one.trans h.1.2.2) h.2.2.2⟩
  intro x h
  rw [← show coupledDen (T x) 0 (Q x) (B x) = 1-T x*Q x by rw [coupled_eq]; ring]
  exact coupled_lower h le_rfl (by norm_num)

end
end Domino.Motif.Eight.Station
