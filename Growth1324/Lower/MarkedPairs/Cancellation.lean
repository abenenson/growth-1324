module

public import Growth1324.Lower.MarkedPairs.MarkedWords

/-! # Cancellation and the singleton boundary series

For positive `t` and `B t` and nonnegative discriminant, the zero `p t`
determines the unmarked generating function. A second factorization
then gives the marked value for `s ≠ 0`, `s ≠ p t` and `1 - k t * s ≠ 0` under the singleton equation.
-/
@[expose] public section
namespace Domino.Motif.Tilt
open Real
noncomputable section

variable (v : Tilt) (t : ℝ)

def L := v.ell+t*v.a
def B := 1-t*(1+v.x+t*v.a)
def disc := v.B t ^ 2 - 4*t^2*v.x*v.L t
def root := 2 / (v.B t + √(v.disc t))
def p := t*v.x*v.root t
def u := v.root t/(1+v.p t)
def k := t*v.L t*v.root t
def run (s : ℝ) := v.u t/(1-v.k t*s)

theorem quadratic (hb : 0 < v.B t) (hd : 0 ≤ v.disc t) :
    1 + t^2*v.x*v.L t*v.root t ^ 2 = v.B t * v.root t := by
  have e := Real.sq_sqrt hd
  have hp : 0 < v.B t + √(v.disc t) := by positivity
  unfold root
  field_simp
  have h : v.disc t = v.B t ^ 2 - 4*t^2*v.x*v.L t := rfl
  linarith only [e,h]

theorem factor_h (hb : 0 < v.B t) (hd : 0 ≤ v.disc t) (s : ℝ) (hs : s ≠ 0) :
    v.h s t*s*v.root t = (s-v.p t)*(1-v.k t*s) := by
  have e := v.quadratic t hb hd
  rw [show v.h s t = v.B t - t*v.L t*s - v.x*t/s by
    unfold h B L d b
    ring]
  unfold p k
  rw [sub_mul, div_mul_cancel₀ _ hs]
  linarith only [congrArg (s * ·) e]

theorem p_pos (ht : 0 < t) (hb : 0 < v.B t) : 0 < v.p t := by
  have := v.pos
  unfold p root
  positivity

theorem zero_h (ht : 0 < t) (hb : 0 < v.B t) (hd : 0 ≤ v.disc t) :
    v.h (v.p t) t = 0 := by
  have hp := v.p_pos t ht hb
  have hr : 0 < v.root t := by unfold root; positivity
  have h := v.factor_h t hb hd _ hp.ne'
  rw [sub_self,zero_mul] at h
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hr.ne')).resolve_right hp.ne'

/-- The zero of h forces a boundary value even when the marked value
at the site is unknown. -/
theorem cancel (ht : 0 < t) (hb : 0 < v.B t) (hd : 0 ≤ v.disc t)
    {G G₀ F Fl : ℝ}
    (eq : v.h (v.p t) t * G = F + v.d (v.p t) t * Fl - v.b (v.p t) t * G₀) :
    G₀ = (F + v.d (v.p t) t * Fl) / v.b (v.p t) t := by
  have hp := v.p_pos t ht hb
  have hx := v.pos
  rw [v.zero_h t ht hb hd,zero_mul] at eq
  apply (eq_div_iff (show v.b (v.p t) t ≠ 0 by unfold b; positivity)).mpr
  linarith only [eq]

theorem singleton (ht : 0 < t) (hb : 0 < v.B t) (hd : 0 ≤ v.disc t)
    {G₀ Gp : ℝ} (eq : v.h (v.p t) t * Gp = 1 - v.b (v.p t) t * G₀) :
    G₀ = v.u t := by
  have h := v.cancel t ht hb hd (G := Gp) (G₀ := G₀) (F := 1) (Fl := 0) (by simpa)
  have hx := v.pos
  have hp := v.p_pos t ht hb
  rw [h, mul_zero,add_zero,b,u]
  field_simp
  unfold p
  ring

theorem run_value (ht : 0 < t) (hb : 0 < v.B t) (hd : 0 ≤ v.disc t)
    {s G : ℝ} (hs : s ≠ 0) (hs' : s ≠ v.p t) (hk : 1-v.k t*s ≠ 0)
    (eq : v.h s t * G = 1 - v.b s t * v.u t) : G = v.run t s := by
  have hp := v.p_pos t ht hb
  have aux : v.u t * (1+v.p t) = v.root t := div_mul_cancel₀ _ (by positivity)
  have hh : (1-v.b s t*v.u t)*s*v.root t = (s-v.p t)*v.u t := by
    rw [b]
    field_simp
    unfold p at aux ⊢
    linarith only [congrArg (s * ·) aux]
  rw [run,eq_div_iff hk]
  apply mul_left_cancel₀ (sub_ne_zero.mpr hs')
  calc
    _ = v.h s t*s*v.root t*G := by rw [v.factor_h t hb hd s hs]; ring
    _ = v.h s t*G*s*v.root t := by ring
    _ = _ := by rw [eq,hh]

def qe := 1 + v.x*(v.u t-1) + v.j*t*v.u t + v.a*t

theorem boundary (ht : 0 < t) (hb : 0 < v.B t) (hd : 0 ≤ v.disc t) :
    v.u t * (1 - t*v.qe t) = 1 := by
  have hx := v.pos
  have hp := v.p_pos t ht hb
  have q := v.quadratic t hb hd
  unfold qe u
  field_simp
  unfold p
  unfold B L ell at q
  field_simp at q
  linarith only [q]

end
end Domino.Motif.Tilt
