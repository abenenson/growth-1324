module

public import Growth1324.Lower.Analytic.Branch.ChildListEquation
public import Growth1324.Lower.Analytic.Branch.BranchIsSeries

/-! # Elimination of the non-value coordinates

The empty and value equations are scalar. All four remaining coordinates
use the same two-by-two system, with only two distinct determinants.
`eliminate` recovers precisely the entries used by the kernel.
-/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights
noncomputable section

def simpleDen (t b : ℝ) := 1 - t*b*chosen.x

def simpleQ (t b z c : ℝ) := (1 + t*(b*z+c)) / simpleDen t b

def coupledDen (t b q z : ℝ) :=
  (1-t*q) * simpleDen t b - t*b*t*(chosen.x*q+z)

def solveA (t b q z r u : ℝ) :=
  (simpleDen t b * r + t*b*u) / coupledDen t b q z

def solveQ (t b q z r u : ℝ) :=
  ((1-t*q)*u + t*(chosen.x*q+z)*r) / coupledDen t b q z

theorem solve_simple {t b z c q : ℝ} (ne : simpleDen t b ≠ 0)
    (h : q = 1 + t*(b*(chosen.x*q+z)+c)) : q = simpleQ t b z c := by
  rw [simpleQ, eq_div_iff ne, simpleDen]
  linear_combination h

theorem solve_pair {t b q z r u a y : ℝ} (ne : coupledDen t b q z ≠ 0)
    (ha : a = r + t*(a*q+b*y)) (hy : y = u + t*(a*(chosen.x*q+z)+b*chosen.x*y)) :
    a = solveA t b q z r u ∧ y = solveQ t b q z r u := by
  rw [solveA, solveQ, eq_div_iff ne, eq_div_iff ne, coupledDen, simpleDen]
  constructor
  · linear_combination (1-t*b*chosen.x)*ha + t*b*hy
  linear_combination (1-t*q)*hy + t*(chosen.x*q+z)*ha

/-- Four nonvanishing conditions shared by every coordinate solve. -/
def Safe (t e v : ℝ) (Z C : Six) : Prop :=
  let q := simpleQ t e Z.empty C.empty
  simpleDen t e ≠ 0 ∧ simpleDen t v ≠ 0 ∧
    coupledDen t e q Z.empty ≠ 0 ∧ coupledDen t v q Z.empty ≠ 0

/-- Empty and singleton components are unused by the final linear form. -/
def recovered (t e v : ℝ) (Z C : Six) : Six :=
  let q := simpleQ t e Z.empty C.empty
  let f := simpleQ t v Z.val C.val
  let j := solveQ t e q Z.empty (t*e) (t*(e*Z.single+C.single))
  let l := solveA t v q Z.empty (t*v) (t*(v*Z.l+C.l))
  let u := solveA t v q Z.empty (t*chosen.y*l) (t*(v*Z.tree+C.tree))
  let d := solveA t v q Z.empty (t*l*j + t*l)
    (t*(l*(chosen.x*j+Z.single)+v*Z.ll+C.ll))
  ⟨0,0,1+t*(v*f),l-t*v,u-t*chosen.y*l,d-t*l⟩

/-- Child-list equation with the two explicit source vectors exposed. -/
def qStep (t : ℝ) (A Q Z C : Six) :=
  Six.withStart 1 t ((A.cat ((Q.scale chosen.x).plus Z)).plus C)

theorem eliminate {s t b : ℝ} {A W Q Z C : Six}
    (safe : Safe t A.empty A.val Z C) (red : RedLaw s t A W b)
    (hw : W = Six.withStart 1 t (A.cat Q)) (hq : Q = qStep t A Q Z C) :
    chosen.J s t W = chosen.J s t (recovered t A.empty A.val Z C) := by
  have qempty := congrArg Six.empty hq
  have qsingle := congrArg Six.single hq
  have qval := congrArg Six.val hq
  have ql := congrArg Six.l hq
  have qtree := congrArg Six.tree hq
  have qll := congrArg Six.ll hq
  simp only [qStep, Six.cat, Six.withStart, Six.plus, Six.scale] at qempty qsingle qval ql qtree qll
  have wsingle := congrArg Six.single hw
  have wval := congrArg Six.val hw
  have wl := congrArg Six.l hw
  have wtree := congrArg Six.tree hw
  have wll := congrArg Six.ll hw
  simp only [Six.cat, Six.withStart] at wsingle wval wl wtree wll
  obtain ⟨he,hv,hj,hl⟩ := safe
  have e := solve_simple he qempty
  have v := solve_simple hv qval
  rw [← e] at hj hl
  have j := (solve_pair (a := A.single) (y := Q.single)
    (r := t*A.empty) (u := t*(A.empty*Z.single+C.single)) hj
    (by linear_combination red.single + wsingle - t*red.empty)
    (by linear_combination qsingle)).2
  have l := (solve_pair (a := A.l) (y := Q.l)
    (r := t*A.val) (u := t*(A.val*Z.l+C.l)) hl
    (by linear_combination red.last + wl)
    (by linear_combination ql)).1
  have u := (solve_pair (a := A.tree) (y := Q.tree)
    (r := t*chosen.y*A.l) (u := t*(A.val*Z.tree+C.tree)) hl
    (by linear_combination red.tree + wtree)
    (by linear_combination qtree)).1
  have d := (solve_pair (a := A.ll) (y := Q.ll)
    (r := t*A.l*Q.single + t*A.l)
    (u := t*(A.l*(chosen.x*Q.single+Z.single)+A.val*Z.ll+C.ll)) hl
    (by linear_combination red.two + wll)
    (by linear_combination qll)).1
  dsimp only [J, recovered]
  rw [← e, ← v, ← j, ← l, ← u, ← d, ← wval, red.tree, red.two, red.last]
  ring

def safeAt (s t a : ℝ) := Safe t (u t) a (lastSix s t) (wholeSix s t)

/-- The eight-price kernel, expressed in the three free variables only. -/
def kernel8 (z : Point) :=
  let s := z.1
  let t := z.2.1
  let a := z.2.2
  chosen.J s t (recovered t (u t) a (lastSix s t) (wholeSix s t)) - chosen.H s t*a
/-- On a regular branch under the marker, size and safety bounds below, substituting the actual series into `kernel8` recovers `rawK`. -/
theorem Regular.kernel8_value {T Y : ℝ → ℝ} {w x s : ℝ}
    (h : Regular T Y w) (hx : x ∈ Set.Ioo 0 w) (hs : 0 < s)
    (le : s ≤ x) (sm : s ≤ 1) (hu : T x < 1/5)
    (safe : safeAt s (T x) (localValue s (T x))) :
    kernel8 (s,T x,localValue s (T x)) = rawK s (T x) := by
  have a := h.six_site weight_one hx hs.le le
  rw [← local_series] at a
  have b := h.empty_value hx hu.le s
  unfold safeAt at safe
  rw [← a, ← b] at safe
  have e := eliminate safe (h.red weight_one hx hs le)
    (h.blue hx hs.le le) (h.weighted_list hx hs le sm hu)
  rw [a,b] at e
  dsimp only [kernel8,rawK]
  rw [e]

theorem kernel8_axis (a : ℝ) : kernel8 (0,0,a) = 1-a := by
  simp [kernel8, recovered, J, H, dl, dt, dll]

theorem safe_axis (s a : ℝ) : safeAt s 0 a := by
  simp [safeAt, Safe, simpleDen, coupledDen]

end
end Domino.Motif.Eight
