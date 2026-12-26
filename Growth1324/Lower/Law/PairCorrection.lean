module

public import Growth1324.Lower.MarkedPairs.BranchIdentities
public import Growth1324.Shared.Forest

/-! # The size-two correction in red runs

Use actual ordered forests. Consuming a nonempty suffix attaches a new
parent whose marker is exceptional precisely for a single leaf child.
At a fixed `t ≤ 1` the kernel uses the tilt with `j` replaced by `j + t e y`.
The last-leaf coefficient still needs its own correction.
-/
@[expose] public section
namespace Domino.Motif.Twig
open Forest
noncomputable section

def x : ℝ := 730/1000
def j : ℝ := -194/1000
def a : ℝ := 208/1000
def e : ℝ := -92/1000
def y := x+j+a
def ell := 1+j/x
def m := a+e*y/x
def β (t : ℝ) := e*(t^2*y)

/-- The child forest of a tree of size two. -/
def leaf := node nil nil

/-- Basic part controlled by the first root of a nonempty red list. -/
def basic (c : Forest) := if c = nil then x+j else if c = leaf then x+e else x

/-- Price on unmirrored red roots, including the supplement for a sole leaf. -/
def price : Forest → ℝ
  | nil => 1
  | node c f => basic c + if c = nil ∧ f = nil then a else 0

/-- Ordinary blue order has the test at the last root. -/
def blue (f : Forest) := price f.mirror

variable (s t : ℝ)

def factor (c : Forest) := 1 + basic c / x * s

def marker : Forest → ℝ
  | nil => 1
  | node c f => factor s c * marker f

/-- Marker after stripping a terminal leaf, or zero if none. -/
def last : Forest → ℝ
  | nil => 0
  | node c nil => if c = nil then 1 else 0
  | node c (node d f) => factor s c * last (node d f)

/-- Sum over nonempty suffixes. Include each new parent's marker. -/
def attach : Forest → ℝ
  | nil => 0
  | node c f => price (node c f) * factor s (node c f) + factor s c * attach f

/-- Append a leaf or take a nonempty suffix. -/
def step (f : Forest) := t*(factor s nil * marker s f + attach s f)

def d (s t : ℝ) := t*(a + m*s)

theorem pos : 0 < x := by norm_num [x]

theorem price_pos (f : Forest) : 0 < price f := by
  cases f with
  | nil => exact zero_lt_one
  | node c f =>
    simp only [price,basic]
    split_ifs <;> norm_num [x,j,e,a]

/-- The last-root test in blue order, with all three special cases. -/
theorem blue_snoc (f c : Forest) :
    blue (f.join (node c nil)) = basic c + if c = nil ∧ f = nil then a else 0 := by
  have em (u : Forest) : u.mirror = nil ↔ u = nil :=
    ⟨fun h ↦ by simpa [mirror] using congrArg mirror h, fun h ↦ by rw [h]; rfl⟩
  have el : c.mirror = leaf ↔ c = leaf :=
    ⟨fun h ↦ by simpa [leaf,mirror,join] using congrArg mirror h, fun h ↦ by rw [h]; rfl⟩
  rw [blue,mirror_join]
  change price (node c.mirror f.mirror) = _
  simp only [price,basic,em,el]

theorem marker_join (f g : Forest) :
    marker s (f.join g) = marker s f * marker s g := by
  induction f with
  | nil => simp [marker,join]
  | node c f _ ih => rw [join,marker,marker,ih,mul_assoc]

theorem last_join (f g : Forest) :
    last s (f.join g) = (if g = nil then last s f else 0) + marker s f * last s g := by
  cases g with
  | nil => simp [last]
  | node c g =>
    simp only [reduceCtorEq,ite_false,zero_add]
    induction f with
    | nil => simp [join,marker]
    | node u f _ ih =>
      cases f with
      | nil => simp [join,last,marker]
      | node v f =>
        simp only [join] at ih ⊢
        rw [last,ih]
        simp only [marker,mul_assoc]

/-- The extra marker on a parent of a sole leaf contributes e y / x. -/
theorem attach_eq (f : Forest) :
    s * attach s f = x*(1+s)*(marker s f-1) + s*(a+m*s)*last s f := by
  induction f with
  | nil => simp [attach,marker,last]
  | node c f _ ih =>
    have h : s*basic c = x*(factor s c-1) := by
      rw [factor,add_sub_cancel_left,← mul_assoc,mul_div_cancel₀ _ pos.ne',mul_comm]
    rw [attach,mul_add,mul_left_comm s (factor s c),ih,marker]
    cases f with
    | nil =>
      by_cases hc : c = nil
      · subst c
        norm_num [marker,price,last,basic,factor,leaf,m,y,x,j,e,a]
        ring
      simp only [price,hc,false_and,ite_false,add_zero,last,marker]
      have eq : factor s (node c nil) = 1+s := by simp [factor,basic,leaf,hc,pos.ne']
      rw [eq]
      linear_combination (1+s) * h
    | node u f =>
      have eq : factor s (node c (node u f)) = 1+s := by
        simp [factor,basic,leaf,pos.ne']
      simp only [price,reduceCtorEq,and_false,ite_false,add_zero,eq,last]
      linear_combination (1+s) * h

/-- Absorb the two-vertex correction into the old tilt at a fixed t. -/
def effective (t : ℝ) (ht : t ≤ 1) : Tilt where
  x := x
  j := j+t*e*y
  a := a
  pos := pos
  leaf := by unfold y x j e a; linarith
  single := by unfold y x j e a; linarith

variable (ht : t ≤ 1)
include ht

theorem kernel :
    (effective t ht).h s t =
      1-t*(1+ell*s)-t*d s t-(effective t ht).b s t := by
  unfold Tilt.h Tilt.d Tilt.ell d m ell
  simp only [effective]
  ring

theorem boundary :
    (effective t ht).qe t =
      1+x*((effective t ht).u t-1)+j*t*(effective t ht).u t+a*t+β t*(effective t ht).u t := by
  simp only [Tilt.qe,effective,β]
  ring

theorem denominator : (effective t ht).X t = x+j*t+β t := by
  simp only [Tilt.X,effective,β]
  ring

theorem step_eq (hs : s ≠ 0) (f : Forest) :
    step s t f = (t*(1+ell*s)+(effective t ht).b s t)*marker s f +
      d s t*last s f - (effective t ht).b s t := by
  have eq := attach_eq s f
  have h : factor s nil = 1+ell*s := by norm_num [factor,ell,basic,x,j]
  rw [step,h,d]
  change _ = (t*(1+ell*s)+x*t*(1+1/s))*_+_ - x*t*(1+1/s)
  apply mul_left_cancel₀ hs
  rw [show s * (t * ((1 + ell*s)*marker s f + attach s f)) =
    t * (s * ((1 + ell*s)*marker s f) + s*attach s f) by ring,eq]
  field_simp
  ring

/-- The red-run identity for `s ≠ 0` and `t ≤ 1`, given both attachment identities and a summable
family generated by the one-step forest attachments. -/
theorem red_run {ι : Type} (u : ι → ℝ) (w : ι → Forest) (hs : s ≠ 0)
    (sum0 : Summable u) (sum : Summable fun i ↦ u i * marker s (w i))
    (sumL : Summable fun i ↦ u i * last s (w i))
    {F Fl G G0 Gl : ℝ} (mass : G = ∑' i, u i * marker s (w i))
    (empty : G0 = ∑' i, u i) (terminal : Gl = ∑' i, u i * last s (w i))
    (start : G = F + ∑' i, u i * step s t (w i)) (leafEq : Gl = Fl + t*G) :
    (effective t ht).h s t * G = F + d s t * Fl - (effective t ht).b s t * G0 := by
  let b := (effective t ht).b s t
  let c := t*(1+ell*s)+b
  have eq (i : ι) : u i * step s t (w i) =
      c * (u i * marker s (w i)) + d s t * (u i * last s (w i)) - b * u i := by
    rw [step_eq s t ht hs]
    unfold c b
    ring
  have h₁ := sum.mul_left c
  have h₂ := sumL.mul_left (d s t)
  have h₃ := sum0.mul_left b
  simp only [eq,(h₁.add h₂).tsum_sub h₃,h₁.tsum_add h₂,tsum_mul_left,
    ← mass,← empty,← terminal,leafEq] at start
  rw [kernel]
  unfold c b at start
  linarith only [start]

end
end Domino.Motif.Twig
