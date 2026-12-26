module

public import Growth1324.Lower.Analytic.Kernel.SignedSource

/-! # First variations of the shared scalar solves -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section


/-- Value and first variation at zero perturbation. -/
structure Jet (g : ℝ → ℝ) (a b : ℝ) : Prop where
  value : g 0 = a
  slope : HasDerivAt g b 0

variable {f g : ℝ → ℝ} {a b c d t : ℝ}

theorem jet_const (a : ℝ) : Jet (fun _ ↦ a) a 0 := by
  exact ⟨rfl,hasDerivAt_const _ _⟩

theorem jet_line (a b : ℝ) : Jet (fun r ↦ a+r*b) a b := by
  exact ⟨by simp,by simpa only [one_mul] using
    ((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a⟩

theorem Jet.add (h : Jet f a b) (k : Jet g c d) : Jet (fun r ↦ f r + g r) (a+c) (b+d) := by
  exact ⟨congrArg₂ (· + ·) h.value k.value,h.slope.add k.slope⟩

theorem Jet.sub (h : Jet f a b) (k : Jet g c d) : Jet (fun r ↦ f r - g r) (a-c) (b-d) := by
  exact ⟨congrArg₂ (· - ·) h.value k.value,h.slope.sub k.slope⟩

theorem Jet.mul (h : Jet f a b) (k : Jet g c d) :
    Jet (fun r ↦ f r * g r) (a*c) (b*c+a*d) := by
  have p := h.slope.mul k.slope
  rw [h.value,k.value] at p
  exact ⟨congrArg₂ (· * ·) h.value k.value,p⟩

theorem Jet.scale (h : Jet f a b) (t : ℝ) :
    Jet (fun r ↦ t*f r) (t*a) (t*b) := by
  exact ⟨by rw [h.value],h.slope.const_mul t⟩

theorem Jet.ratio (h : Jet f a b) (k : Jet g c d) {v u : ℝ}
    (nz : c ≠ 0) (val : a = v*c) (der : b = u*c+v*d) :
    Jet (fun r ↦ f r / g r) v u := by
  have p := h.slope.div k.slope (k.value.trans_ne nz)
  rw [h.value,k.value] at p
  have e : (b*c-a*d)/c^2 = u := by
    rw [div_eq_iff (pow_ne_zero _ nz),val,der]
    ring
  rw [e] at p
  exact ⟨by rw [h.value,k.value,div_eq_iff nz,val],p⟩

theorem Jet.den (h : Jet f a b) (t : ℝ) :
    Jet (fun r ↦ simpleDen t (f r)) (simpleDen t a) (-(t*b*chosen.x)) := by
  simpa only [simpleDen, mul_zero, add_zero, zero_sub] using
    (jet_const 1).sub ((h.scale t).mul (jet_const chosen.x))

theorem Jet.simple (h : Jet f a b) (k : Jet g c d) {v u z : ℝ}
    (nz : simpleDen t a ≠ 0) (val : v = 1+t*(a*(chosen.x*v+z)+c))
    (der : u = t*(b*(chosen.x*v+z)+a*chosen.x*u+d)) :
    Jet (fun r ↦ simpleQ t (f r) z (g r)) v u := by
  apply ((jet_const 1).add (((h.mul (jet_const z)).add k).scale t)).ratio (h.den t) nz
  · unfold simpleDen
    linear_combination -val
  unfold simpleDen
  linear_combination -der

theorem Jet.pair {R U : ℝ → ℝ} {r u dr du q dq z m n dm dn : ℝ}
    (h : Jet f a b) (k : Jet g q dq) (l : Jet R r dr) (p : Jet U u du)
    (nz : coupledDen t a q z ≠ 0)
    (ha : m = r + t*(m*q+a*n))
    (hy : n = u + t*(m*(chosen.x*q+z)+a*chosen.x*n))
    (da : dm = dr + t*(dm*q+m*dq+b*n+a*dn))
    (dy : dn = du + t*(dm*(chosen.x*q+z)+m*(chosen.x*dq)+
      b*chosen.x*n+a*chosen.x*dn)) :
    Jet (fun i ↦ solveA t (f i) (g i) z (R i) (U i)) m dm ∧
    Jet (fun i ↦ solveQ t (f i) (g i) z (R i) (U i)) n dn := by
  have s := h.den t
  have j := (jet_const 1).sub (k.scale t)
  have x := (k.scale chosen.x).add (jet_const z)
  have d := (j.mul s).sub (((h.scale t).mul (jet_const t)).mul x)
  constructor
  · apply ((s.mul l).add ((h.scale t).mul p)).ratio d nz
    · unfold simpleDen
      linear_combination -(1-t*a*chosen.x)*ha - t*a*hy
    unfold simpleDen
    linear_combination -(1-t*a*chosen.x)*da - t*a*dy + t*b*chosen.x*ha - t*b*hy
  apply ((j.mul p).add ((x.scale t).mul l)).ratio d nz
  · unfold simpleDen
    linear_combination -(1-t*q)*hy - t*(chosen.x*q+z)*ha
  unfold simpleDen
  linear_combination -(1-t*q)*dy - t*(chosen.x*q+z)*da + t*dq*hy - t*chosen.x*dq*ha

def markedW (t : ℝ) (A Q dA dQ : Six) :=
  Six.withStart 0 t ((dA.cat Q).plus (A.cat dQ))

def markedQ (t : ℝ) (A Q Z B dA dQ : Six) :=
  Six.withStart 0 t (((dA.cat ((Q.scale chosen.x).plus Z)).plus
    (A.cat (dQ.scale chosen.x))).plus B)

theorem markedQ_eq {A Q Z P dA dW dQ : Six} (ht : 0 < t)
    (hw : dW = markedW t A Q dA dQ) (hq : dQ = deltaQ t dA dW Z P) :
    dQ = markedQ t A Q Z (P.scale t⁻¹) dA dQ := by
  rw [hw] at hq
  refine hq.trans ?_
  simp only [deltaQ,markedW,markedQ,Six.scale,Six.cat,Six.plus,Six.withStart,Six.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> field_simp <;> ring

/-- The two systems are finite identities of unmarked and once-marked sums. -/
structure Variation (s t : ℝ) (Z C B A W Q dA dW dQ : Six) (a b : ℝ) : Prop where
  safe : Safe t A.empty A.val Z C
  red : RedLaw s t A W a
  blue : W = Six.withStart 1 t (A.cat Q)
  child : Q = qStep t A Q Z C
  dRed : RedLaw s t dA dW b
  dBlue : dW = markedW t A Q dA dQ
  dChild : dQ = markedQ t A Q Z B dA dQ

/-- Linear interpolation of the direct source in the child equation. -/
def offset (C B : Six) (r : ℝ) := C.plus (B.scale r)

variable {s : ℝ} {Z C B A W Q dA dW dQ : Six}
  (h : Variation s t Z C B A W Q dA dW dQ a b)

include h in
theorem Variation.empty :
    Jet (fun r ↦ simpleQ t (A.empty+r*dA.empty) Z.empty (offset C B r).empty)
      Q.empty dQ.empty := by
  have q := congrArg Six.empty h.child
  have d := congrArg Six.empty h.dChild
  simp only [qStep,markedQ,Six.scale,Six.withStart,Six.cat,Six.plus] at q d
  apply (jet_line A.empty dA.empty).simple (jet_line C.empty B.empty) h.safe.1 q
  linear_combination d

include h in
theorem Variation.value :
    Jet (fun r ↦ simpleQ t (A.val+r*dA.val) Z.val (offset C B r).val)
      Q.val dQ.val := by
  have q := congrArg Six.val h.child
  have d := congrArg Six.val h.dChild
  simp only [qStep,markedQ,Six.scale,Six.withStart,Six.cat,Six.plus] at q d
  apply (jet_line A.val dA.val).simple (jet_line C.val B.val) h.safe.2.1 q
  linear_combination d

include h in
theorem Variation.denoms :
    coupledDen t A.empty Q.empty Z.empty ≠ 0 ∧ coupledDen t A.val Q.empty Z.empty ≠ 0 := by
  have e := h.empty.value
  simp only [offset,Six.plus,Six.scale,zero_mul,add_zero] at e
  rw [← e]
  exact h.safe.2.2

end
end Domino.Motif.Eight
