module

public import Growth1324.Lower.Markers.Response.LastSourceBounds

/-! # Coupled first variations of the empty and singleton child solves -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory
open Station Set
noncomputable section

set_option maxHeartbeats 500000

def shiftU (t : ℝ) := t*u t/Short.D t (u t)
def shiftQ (t : ℝ) := (1-t*Short.q t)/Short.D t (u t)
def shiftJ (t : ℝ) :=
  (t*(((1-t*Short.q t)*Short.zs t+t*(chosen.x*Short.q t+Short.ze t))*shiftU t +
    t*(u t*chosen.x-(u t*Short.zs t+Short.cs t))*shiftQ t) +
    Short.single t*(t*shiftQ t+t*(chosen.x+t*Short.ze t)*shiftU t))/Short.D t (u t)

def moveQ (t r : ℝ) :=
  simpleQ t (u t+r*shiftU t) (Short.ze t) (Short.ce t+r*t⁻¹)

def moveJ (t r : ℝ) :=
  let e := u t+r*shiftU t
  solveQ t e (moveQ t r) (Short.ze t) (t*e) (t*(e*Short.zs t+Short.cs t))

theorem detForm (t v q z : ℝ) :
    coupledDen t v q z = 1-t*q-t*(chosen.x+t*z)*v := by
  unfold coupledDen simpleDen
  ring

variable {t : ℝ}

theorem childQJet (ht : 0 < t) (hp : 0 < Short.P t (u t)) (he : 0 < Short.D t (u t)) :
    Jet (moveQ t) (Short.q t) (shiftQ t) := by
  apply (jet_line (u t) (shiftU t)).simple (jet_line (Short.ce t) t⁻¹)
  · rw [Short.simple]
    exact hp.ne'
  · have a := (div_mul_cancel₀ (1+t*(u t*Short.ze t+Short.ce t)) hp.ne')
    change Short.q t * Short.P t (u t) = _ at a
    unfold Short.P at a
    linear_combination a
  unfold shiftQ shiftU
  field_simp
  unfold Short.D
  ring

theorem childJJet (hq : Jet (moveQ t) (Short.q t) (shiftQ t))
    (he : 0 < Short.D t (u t)) : Jet (moveJ t) (Short.single t) (shiftJ t) := by
  have e := jet_line (u t) (shiftU t)
  have a := (jet_const 1).sub (hq.scale t)
  have g := (e.mul (jet_const (Short.zs t))).add (jet_const (Short.cs t))
  have x := (hq.scale chosen.x).add (jet_const (Short.ze t))
  have num := (a.mul (g.scale t)).add ((x.scale t).mul (e.scale t))
  have den := a.sub (e.scale (t*(chosen.x+t*Short.ze t)))
  unfold moveJ solveQ
  simp only [detForm]
  apply num.ratio den he.ne'
  · rw [show 1-t*Short.q t-t*(chosen.x+t*Short.ze t)*u t = Short.D t (u t) from rfl]
    rw [Short.single,div_mul_cancel₀ _ he.ne']
    ring
  rw [show 1-t*Short.q t-t*(chosen.x+t*Short.ze t)*u t = Short.D t (u t) from rfl]
  rw [shiftJ,div_mul_cancel₀ _ he.ne']
  ring

/-- Independent cancellation of the two explicit singleton-source terms in the numerator. -/
theorem shiftJCheck (he : 0 < Short.D t (u t)) :
    Short.D t (u t)^2 * shiftJ t =
      t*t*(u t*(chosen.x+t*Short.ze t)-(1-t*Short.q t)*Short.cs t) +
      t*Short.single t*((1-t*Short.q t)+t*(chosen.x+t*Short.ze t)*u t) := by
  unfold shiftJ shiftU shiftQ
  field_simp
  ring

end
end Domino.Motif.Eight.Trajectory
