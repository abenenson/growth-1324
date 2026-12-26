module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Red root words and the leaf-child tilt

A bit says whether a root is a leaf. On the red side the order of
children is reversed when evaluating their weight, so the first
consumed root controls the basic part of a nonempty attachment.
-/
@[expose] public section
namespace Domino.Motif
open Real
noncomputable section

structure Tilt where
  x : ℝ
  j : ℝ
  a : ℝ
  pos : 0 < x
  leaf : 0 < x+j
  single : 0 < x+j+a

def c17 : Tilt := ⟨70/100,-15/100,19/100,by norm_num,by norm_num,by norm_num⟩

namespace Tilt
variable (v : Tilt) (s t : ℝ)

def ell := 1 + v.j/v.x

def basic (b : Bool) := if b then v.x+v.j else v.x

/-- Four child-list classes, in red order. -/
def weight : List Bool → ℝ
  | [] => 1
  | [true] => v.x+v.j+v.a
  | b :: _ => v.basic b

theorem weight_pos (w : List Bool) : 0 < v.weight w := by
  match w with
  | [] => exact zero_lt_one
  | true :: [] => exact v.single
  | true :: _ :: _ => exact v.leaf
  | false :: _ => exact v.pos

def factor (b : Bool) := if b then 1+v.ell*s else 1+s

def marker (w : List Bool) := (w.map (v.factor s)).prod

/-- Marker of the prefix preceding a terminal leaf. -/
def last (v : Tilt) (s : ℝ) : List Bool → ℝ
  | [] => 0
  | [b] => if b then 1 else 0
  | b :: c :: w => v.factor s b * v.last s (c::w)

theorem marker_append (u w : List Bool) :
    v.marker s (u++w) = v.marker s u * v.marker s w := by
  simp [marker]

theorem last_append (u w : List Bool) :
    v.last s (u++w) = (if w = [] then v.last s u else 0) + v.marker s u * v.last s w := by
  induction u with
  | nil => simp [marker,last]
  | cons b u ih =>
    cases w with
    | nil => simp [last]
    | cons c w =>
      simp only [List.cons_append, List.cons_ne_nil, ite_false, zero_add] at ih ⊢
      cases u with
      | nil => simp [last,marker]
      | cons d u =>
        simp only [List.cons_append] at ih ⊢
        rw [last,ih]
        simp [marker,mul_assoc]

/-- Basic contributions from every nonempty suffix, before adding
the singleton correction. -/
def cuts (v : Tilt) (s : ℝ) : List Bool → ℝ
  | [] => 0
  | b :: w => v.basic b + v.factor s b * v.cuts s w

theorem telescope (w : List Bool) :
    s * v.cuts s w = v.x * (v.marker s w - 1) := by
  induction w with
  | nil => simp [cuts,marker]
  | cons b w ih =>
    rw [cuts, mul_add, mul_left_comm s (v.factor s b), ih]
    have h : s * v.basic b = v.x * (v.factor s b - 1) := by
      cases b
      · simp [basic,factor,mul_comm]
      have := v.pos
      simp [basic,factor,ell]
      field_simp
    rw [h]
    simp only [marker,List.map_cons,List.prod_cons]
    ring

/-- Total over suffix attachments of the true weight of the child
list times the marker of the roots that remain. -/
def attach (v : Tilt) (s : ℝ) : List Bool → ℝ
  | [] => 0
  | b :: w => v.weight (b::w) + v.factor s b * v.attach s w

theorem supplement (w : List Bool) :
    v.attach s w = v.cuts s w + v.a * v.last s w := by
  induction w with
  | nil => simp [attach,cuts,last]
  | cons b w ih =>
    cases w with
    | nil => cases b <;> simp [attach,cuts,weight,basic,last]
    | cons c w =>
      rw [attach,cuts,last,ih]
      have he : v.weight (b::c::w) = v.basic b := by cases b <;> rfl
      rw [he]
      ring

def b := v.x*t*(1+1/s)
def d := t*v.a*(1+s)
def h := 1-t*(1+v.ell*s)-t*v.d s t-v.b s t

/-- Append one red vertex, either a new leaf or a parent of a suffix. -/
def step (w : List Bool) :=
  t*((1+v.ell*s)*v.marker s w + (1+s)*v.attach s w)

theorem step_eq (hs : s ≠ 0) (w : List Bool) :
    v.step s t w = (t*(1+v.ell*s)+v.b s t)*v.marker s w +
      v.d s t*v.last s w - v.b s t := by
  have e : v.cuts s w = v.x * (v.marker s w - 1) / s :=
    (eq_div_iff hs).mpr (by rw [mul_comm]; exact v.telescope s w)
  rw [step,supplement,e]
  unfold b d
  field_simp
  ring

/-- The marker of the extra leaf after stripping it is exactly the old
marker. A nonempty attachment ends in a nonleaf. -/
theorem leaf_step (w : List Bool) :
    v.last s (w ++ [true]) = v.marker s w ∧ v.last s (w ++ [false]) = 0 := by
  rw [last_append,last_append]
  simp [last]

/-- The aggregate identity for summable word sums satisfying both closure equations at `s ≠ 0`.
G is the marker of the red closure, G0 the same sum at zero, and Gl the
weight with the terminal leaf stripped. -/
theorem red_run {ι : Type} (u : ι → ℝ) (w : ι → List Bool) (hs : s ≠ 0)
    (sum0 : Summable u)
    (sum : Summable fun i ↦ u i * v.marker s (w i))
    (sumL : Summable fun i ↦ u i * v.last s (w i))
    {F Fl G G0 Gl : ℝ}
    (mass : G = ∑' i, u i * v.marker s (w i))
    (empty : G0 = ∑' i, u i)
    (leaf : Gl = ∑' i, u i * v.last s (w i))
    (start : G = F + ∑' i, u i * v.step s t (w i))
    (terminal : Gl = Fl + t*G) :
    v.h s t * G = F + v.d s t * Fl - v.b s t * G0 := by
  let c := t*(1+v.ell*s)+v.b s t
  have e (i : ι) :
      u i * v.step s t (w i) =
        c * (u i * v.marker s (w i)) + v.d s t * (u i * v.last s (w i)) -
          v.b s t * u i := by
    rw [v.step_eq s t hs]
    unfold c
    ring
  have h₁ := sum.mul_left c
  have h₂ := sumL.mul_left (v.d s t)
  have h₃ := sum0.mul_left (v.b s t)
  simp only [e, (h₁.add h₂).tsum_sub h₃, h₁.tsum_add h₂, tsum_mul_left,
    ← mass, ← empty, ← leaf,terminal] at start
  unfold c at start
  unfold h
  linarith only [start]

end Tilt
end
end Domino.Motif
