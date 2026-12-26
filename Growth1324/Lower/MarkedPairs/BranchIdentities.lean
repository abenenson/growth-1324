module

public import Growth1324.Lower.MarkedPairs.Cancellation
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Tactic.LinearCombination

/-! # Marked domino identities

Solve the last-blue-root equations and their terminal-leaf components.
Then eliminate the three first variations at a stationary marker.
-/
@[expose] public section
namespace Domino.Motif.Tilt
noncomputable section
variable (v : Tilt) (s t A : ℝ)

def X := v.x+v.j*t
def z₁ := t*v.u t*v.X t
def Q := (1+v.j*t*A+v.a*t*v.run t s)/(1-v.x*t*A)
def W := 1+t*A*v.Q s t A
def Wl := t*v.u t*A*(t*v.qe t+t^2*(v.j*A+v.a*v.run t s))/(1-v.z₁ t*A)
def Ql := v.X t*v.Wl s t A+t^2*(v.j*A+v.a*v.run t s)
def K := v.W s t A + v.d s t*v.Wl s t A - (1-t*(1+v.ell*s)-t*v.d s t)*A
def phi := A + s*v.K s t A/(v.x*t*(1+s))

/-- The two last-blue-root equations and their stripped terminal leaf terms. -/
structure Split (v : Tilt) (s t A : ℝ) (W Q Wl Ql : ℝ) : Prop where
  blue : W = 1+t*A*Q
  tilted : Q = 1+v.x*(W-1)+v.j*t*A+v.a*t*v.run t s
  last : Wl = t*((Wl+t*A)*v.qe t+A*Ql)
  lastTilt : Ql = v.x*Wl+v.j*t*(Wl+t*A)+v.a*t*(t*v.run t s)

theorem solve (hu : v.u t * (1-t*v.qe t) = 1) (hx : 1-v.x*t*A ≠ 0)
    (hz : 1-v.z₁ t*A ≠ 0) {w q wl ql : ℝ} (e : v.Split s t A w q wl ql) :
    q = v.Q s t A ∧ w = v.W s t A ∧ wl = v.Wl s t A ∧ ql = v.Ql s t A := by
  have hq : q = v.Q s t A := by
    rw [Q,eq_div_iff hx]
    linear_combination e.tilted + v.x * e.blue
  have hw : w = v.W s t A := by rw [e.blue,hq,W]
  have hl : wl = v.Wl s t A := by
    rw [Wl,eq_div_iff hz,z₁,X]
    linear_combination v.u t * e.last + t*v.u t*A * e.lastTilt - wl * hu
  refine ⟨hq,hw,hl,?_⟩
  rw [Ql,← hl,X,e.lastTilt]
  ring

theorem phi_value (hs : s ≠ 0) (ht : 0 < t) (hp : 0 < 1+s) {A₀ : ℝ}
    (e : v.h s t*A = v.W s t A + v.d s t*v.Wl s t A - v.b s t*A₀) :
    A₀ = v.phi s t A := by
  have hx := v.pos
  have eq : v.K s t A = v.b s t * (A₀-A) := by
    unfold K
    unfold h at e
    linear_combination -e
  rw [phi,eq,b]
  field_simp
  ring

/-- At the simultaneous equations, the two contributions to the slope
from the moving marker and moving value cancel separately. -/
theorem stationary (ht : 0 < t) (hs : 0 < s) {Ks Ka : ℝ}
    (F : v.x*t*(1+s)+s*Ka = 0) (G : v.K s t A+s*(1+s)*Ks = 0) (dA : ℝ) :
    dA + ((1+s)*(v.K s t A + s*(Ks + Ka*dA))-s*v.K s t A) /
      (v.x*t*(1+s)^2) = 0 := by
  have hx := v.pos
  field_simp
  linear_combination (1+s)*dA*F + G

/-- The first-variation equations at fixed A. P, Pl and Pe are three
evaluations of the direct source. The red marker and the empty red
word are different functionals. -/
structure Variation (v : Tilt) (s t A P Pl Pe : ℝ) (dw dq dl dql de : ℝ) : Prop where
  blue : dw = t*A*dq
  tilted : dq = P + v.x*dw
  empty : de = Pe + v.X t*(t*v.u t^2*de)
  last : dl = t*(dl*v.qe t+(v.Wl s t A+t*A)*de+A*dql)
  lastTilt : dql = Pl + v.X t*dl

def H₁ := t*A/(v.b s t*(1-v.x*t*A))
def D := v.d s t*t*v.u t/(v.b s t*(1-v.z₁ t*A))
def H₂ := v.D s t A * A
def H₃ := v.D s t A * (v.Wl s t A + t*A)/(1-t*v.u t^2*v.X t)

/-- With the stated nonzero denominators, express the normalized variation as a linear combination of `P`, `Pl` and `Pe` before differentiating
along the critical curve. -/
theorem variation (hu : v.u t * (1-t*v.qe t) = 1) (hx : 1-v.x*t*A ≠ 0)
    (hz : 1-v.z₁ t*A ≠ 0) (he : 1-t*v.u t^2*v.X t ≠ 0) (hb : v.b s t ≠ 0)
    {P Pl Pe dw dq dl dql de : ℝ} (e : v.Variation s t A P Pl Pe dw dq dl dql de) :
    (dw+v.d s t*dl)/v.b s t =
      v.H₁ s t A * P + v.H₂ s t A * Pl + v.H₃ s t A * Pe := by
  have e₁ : dw/v.b s t = v.H₁ s t A * P := by
    rw [H₁,div_mul_eq_mul_div,div_eq_div_iff hb (mul_ne_zero hb hx)]
    linear_combination v.b s t * e.blue + v.b s t*t*A*e.tilted
  have e₂ : de = Pe/(1-t*v.u t^2*v.X t) := by
    rw [eq_div_iff he]
    linear_combination e.empty
  have e₃ : dl*(1-v.z₁ t*A) = t*v.u t*((v.Wl s t A+t*A)*de+A*Pl) := by
    rw [z₁]
    linear_combination v.u t * e.last + t*v.u t*A * e.lastTilt - dl * hu
  have e₄ : v.d s t*dl/v.b s t = v.D s t A*((v.Wl s t A+t*A)*de+A*Pl) := by
    rw [D]
    field_simp
    linear_combination v.d s t * e₃
  rw [add_div,e₁,e₄,e₂,H₂,H₃]
  ring

/-- Along a differentiable branch, zero t-slope and the two stationary
equations force zero slope of the unmarked series. This works on a
one-sided domain, including its endpoint. -/
theorem phi_derivative {U : Set ℝ} {T Y : ℝ → ℝ} {dY Ks Ka : ℝ}
    (ht : 0 < T s) (hs : 0 < s)
    (dt : HasDerivWithinAt T 0 U s)
    (dy : HasDerivWithinAt Y dY U s)
    (dk : HasDerivWithinAt (fun r ↦ v.K r (T r) (Y r)) (Ks+Ka*dY) U s)
    (F : v.x*T s*(1+s)+s*Ka = 0)
    (G : v.K s (T s) (Y s)+s*(1+s)*Ks = 0) :
    HasDerivWithinAt (fun r ↦ v.phi r (T r) (Y r)) 0 U s := by
  have hx := v.pos
  have hi : HasDerivWithinAt (fun r : ℝ ↦ r) 1 U s := hasDerivWithinAt_id _ _
  have dc := hasDerivWithinAt_const s U (1:ℝ)
  have den := ((hasDerivWithinAt_const s U v.x).mul dt).mul (dc.add hi)
  have e := dy.add ((hi.mul dk).div den (by dsimp; positivity))
  have he := v.stationary s (T s) (Y s) ht hs F G dY
  convert e using 1
  · rfl
  simp only [Pi.mul_apply,Pi.add_apply,zero_mul,mul_zero,zero_add,add_zero,mul_one,one_mul]
  refine he.symm.trans ?_
  field_simp

end
end Domino.Motif.Tilt
