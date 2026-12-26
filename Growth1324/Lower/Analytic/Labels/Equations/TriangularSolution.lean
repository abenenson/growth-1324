module

public import Growth1324.Lower.Analytic.Labels.Equations.LinearSystem

/-! # Triangular solution of the common six-coordinate transfer -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section


/-- Q and Z include the size factor, as in `transfer`. -/
structure Block where
  t : ℝ
  Q : Six
  R : Six
  Z : Six

namespace Block

variable (m : Block)

def den (r : ℝ) := 1 - m.Q.empty - r*(chosen.x + m.Z.empty)

def valDen := 1 - m.R.val*chosen.x

def Pivots : Prop := m.den m.R.empty ≠ 0 ∧ m.valDen ≠ 0 ∧ m.den m.R.val ≠ 0

def empty (B : Six) := B.empty / m.den m.R.empty

def ke (B : Six) := (chosen.x + m.Z.empty) * m.empty B

def single (B : Six) :=
  let e := m.empty B
  (B.single + m.t*e*m.Q.empty + e*m.Q.single +
    m.R.empty*(e*m.Z.single + m.t*e*m.Z.empty) + m.R.single*m.ke B) / m.den m.R.empty

def kj (B : Six) :=
  chosen.x*m.single B + m.empty B*m.Z.single + (m.single B+m.t*m.empty B)*m.Z.empty

def coeff (p : Six → ℝ) := p m.Q + m.R.val * p m.Z

def valPart (B : Six) (v : ℝ) := (B.val + v*m.coeff Six.val) / m.valDen

def lastPart (B : Six) (v : ℝ) :=
  (B.l + m.R.l*m.ke B + m.t*v*m.coeff Six.empty + v*m.coeff Six.l) / m.den m.R.val

def treePart (B : Six) (v : ℝ) :=
  let l := m.lastPart B v + m.t*v
  (B.tree + m.R.tree*m.ke B + m.t*chosen.y*l*m.coeff Six.empty +
    v*m.coeff Six.tree) / m.den m.R.val

def twoPart (B : Six) (v : ℝ) :=
  let l := m.lastPart B v + m.t*v
  (B.ll + m.R.ll*m.ke B + m.R.l*m.kj B + m.t*l*m.coeff Six.empty +
    l*m.coeff Six.single + v*m.coeff Six.ll) / m.den m.R.val

def solve (B : Six) (v : ℝ) : Six :=
  ⟨m.empty B,m.single B,m.valPart B v,m.lastPart B v,m.treePart B v,m.twoPart B v⟩

theorem recover {A W B : Six} {s b : ℝ} (p : m.Pivots)
    (red : RedLaw s m.t A W b) (h : W = transfer m.Q m.R m.Z B A W) :
    W = m.solve B A.val := by
  have e := congrArg Six.empty h
  have j := congrArg Six.single h
  have v := congrArg Six.val h
  have l := congrArg Six.l h
  have u := congrArg Six.tree h
  have d := congrArg Six.ll h
  simp only [transfer,Six.plus,Six.cat,Six.scale,red.empty,red.single,red.tree,red.two,
    red.last] at e j v l u d
  have a : W.empty = m.empty B := by
    rw [empty,eq_div_iff p.1,den]
    linear_combination e
  have k : W.single = m.single B := by
    dsimp only [single,ke]
    rw [← a,eq_div_iff p.1,den]
    linear_combination j
  have f : W.val = m.valPart B A.val := by
    rw [valPart,eq_div_iff p.2.1,valDen,coeff]
    linear_combination v
  have r : W.l = m.lastPart B A.val := by
    simp only [lastPart,ke,← a,coeff]
    rw [eq_div_iff p.2.2,den]
    linear_combination l
  have g : W.tree = m.treePart B A.val := by
    simp only [treePart,ke,← a,← r,coeff]
    rw [eq_div_iff p.2.2,den]
    linear_combination u
  have y : W.ll = m.twoPart B A.val := by
    simp only [twoPart,ke,kj,← a,← r,← k,coeff]
    rw [eq_div_iff p.2.2,den]
    linear_combination d
  unfold solve
  rw [← a,← k,← f,← r,← g,← y]

end Block

namespace Block

variable (m : Block)

theorem last_offset (B : Six) (v : ℝ) :
    m.lastPart B v = m.lastPart B 0 + v*m.lastPart zeroSix 1 := by
  simp only [lastPart,ke,empty,zeroSix]
  ring

theorem solve_offset (B : Six) (v : ℝ) :
    m.solve B v = (m.solve B 0).plus ((m.solve zeroSix 1).scale v) := by
  have e : m.empty zeroSix = 0 := by simp [empty,zeroSix]
  have k : m.ke zeroSix = 0 := by simp [ke,e]
  have j : m.single zeroSix = 0 := by simp [single,e,k,show zeroSix.single = 0 from rfl]
  have p : m.kj zeroSix = 0 := by simp [kj,e,j]
  simp only [solve,Six.plus,Six.scale,Six.mk.injEq]
  refine ⟨by rw [e,mul_zero,add_zero],by rw [j,mul_zero,add_zero],?_,
    m.last_offset B v,?_,?_⟩
  · simp only [valPart,zeroSix]
    ring
  · simp only [treePart,k,show zeroSix.tree = 0 from rfl]
    rw [m.last_offset B v]
    ring
  simp only [twoPart,k,p,show zeroSix.ll = 0 from rfl]
  rw [m.last_offset B v]
  ring

def divisor (s : ℝ) :=
  chosen.H s m.t - chosen.cs s m.t - chosen.J s m.t (m.solve zeroSix 1)

def rhs (s : ℝ) (B : Six) (b : ℝ) :=
  chosen.J s m.t (m.solve B 0) - chosen.cs s m.t*b
/-- The red law and transfer equation reduce to one scalar equation for `A.val`. -/
theorem residual {A W B : Six} {s b : ℝ} (p : m.Pivots)
    (red : RedLaw s m.t A W b) (h : W = transfer m.Q m.R m.Z B A W) :
    m.rhs s B b = m.divisor s * A.val := by
  have e := red.value
  rw [m.recover p red h,m.solve_offset] at e
  simp only [rhs,divisor,J,Six.plus,Six.scale] at e ⊢
  linear_combination -e

end Block

end
end Domino.Motif.Eight
