module

public import Growth1324.Lower.Analytic.Labels.Equations.LabelEquations

/-! # Finite supplements for an arbitrary sibling test -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section


open Finset
variable {T Y : ℝ → ℝ} {x w s : ℝ}

/-- Prices on the four possible final trees with the test on their children. -/
def lastPrices (G : Obs) : Weights :=
  { chosen with
    j := chosen.j * G nil
    e := chosen.e * G leaf
    h := chosen.h * G twig
    b := chosen.b * G two }

/-- Prices when the tested list is exactly one of the three exceptional lists. -/
def wholePrices (G : Obs) : Weights :=
  { chosen with a := chosen.a * G leaf, i := chosen.i * G twig, o := chosen.o * G two }

theorem last_probe (G : Obs) (c : Forest) :
    lastObs (lastPrices G) c = lastExtra c * G c := by
  have h (z : ℝ) (r : Forest) (p : ℝ) :
      z * G r * p * iso r c = z*p*iso r c*G c := by
    by_cases e : c = r
    · rw [e]
      ring
    simp [iso,e]
  simp only [lastObs,lastPrices,lastExtra,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,h]
  rw [show chosen.j*G nil*iso nil c = chosen.j*iso nil c*G c from by
    simpa only [mul_one] using h chosen.j nil 1]

theorem whole_probe (G : Obs) (a c : Forest) :
    wholeObs (wholePrices G) a c = wholeExtra a c * G (grow a c) := by
  have h (z : ℝ) (r q : Forest) (p : ℝ) :
      iso r a * (z * G (grow r q) * p * iso q c) =
        iso r a * (z*p*iso q c) * G (grow a c) := by
    by_cases e : a = r
    · by_cases u : c = q
      · rw [e,u]
        ring
      simp [iso,u]
    simp [iso,e]
  have n := h chosen.a nil nil 1
  have l := h chosen.i nil leaf chosen.y
  have o := h chosen.o leaf nil 1
  change iso nil a * (chosen.a*G leaf*1*iso nil c) = _ at n
  change iso nil a * (chosen.i*G twig*chosen.y*iso leaf c) = _ at l
  change iso leaf a * (chosen.o*G two*1*iso nil c) = _ at o
  simp only [mul_one] at n o
  simp only [wholeObs,wholePrices,wholeExtra,outer,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    mul_add,add_mul,n,l,o]

theorem Regular.last_test (h : Regular T Y w) (hx : x ∈ Ioo 0 w)
    (hs : 0 < s) (le : s ≤ x) (sm : s ≤ 1) (hi : T x < 1/5)
    {G : Obs} (hg : LinearWeight G) (p : Weights) :
    JoinedSix s (T x) (outer G (lastObs p))
      ((six allCount G s (T x)).cat (lastLocal p s (T x))) := by
  obtain ⟨_,l,_,d,e⟩ := h.small_shapes hx hs le sm hi
  have r (u : Forest) := h.product hx hs.le le hg (weight_iso u)
  have a := r nil
  have c := r leaf
  have g := r twig
  have i := r two
  rw [blank_six] at a
  rw [l] at c
  rw [d] at g
  rw [e] at i
  exact (((a.right_scale p.j).right_add (c.right_scale (p.e*chosen.y))).right_add
    (g.right_scale (p.h*chosen.c))).right_add (i.right_scale (p.b*chosen.d))

theorem Regular.whole_test (h : Regular T Y w) (hx : x ∈ Ioo 0 w)
    (hs : 0 < s) (le : s ≤ x) (sm : s ≤ 1) (hi : T x < 1/5) (p : Weights) :
    JoinedSix s (T x) (wholeObs p) (wholeLocal p s (T x)) := by
  obtain ⟨a,l,c,_,_⟩ := h.small_shapes hx hs le sm hi
  have r (i j : Forest) := h.product hx hs.le le (weight_iso i) (weight_iso j)
  have u := r nil nil
  have g := r nil leaf
  have i := r leaf nil
  rw [a,blank_six] at u
  rw [a,l] at g
  rw [c,blank_six] at i
  exact ((u.right_scale p.a).right_add (g.right_scale (p.i*chosen.y))).add (i.right_scale p.o)

def extraTest (G : Obs) (a c : Forest) :=
  (lastExtra c + wholeExtra a c) * G (grow a c)

theorem extraTest_eq (G : Obs) :
    extraTest G = fromList (priced G) - chosen.x • fromList G := by
  funext a c
  have e := congrFun (congrFun weighted_split a) c
  simp only [fromList,Pi.add_apply,outer,Pi.smul_apply,smul_eq_mul] at e
  simp only [extraTest,fromList,priced,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination -G (grow a c)*e

theorem Regular.test_sum (h : Regular T Y w) (hx : x ∈ Ioo 0 w)
    {G : Obs} (hg : LinearWeight G) (zero : G nil = 0)
    {M : Obs} (hm : ∀ r, |M r| ≤ chosen.marker x r) {y : ℝ}
    (j : HasSum (joined (T x) (extraTest G) (onJoin M)) y) :
    total blueCount (priced G) (T x) M =
      chosen.x * total blueCount G (T x) M + T x * y := by
  have e : extraTest G = fromList (priced G - chosen.x • G) := by
    rw [extraTest_eq]
    funext a c
    simp only [fromList,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [e] at j
  have a := joined_sum j
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,priced,zero,mul_zero,sub_zero,zero_mul,
    zero_add] at a
  apply total_of_raw
  apply (((h.raw_sum hx blue_sub hg hm).mul_left chosen.x).add a).congr_fun
  intro z
  simp only [weighed,priced,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem Regular.priced_split (h : Regular T Y w) (hx : x ∈ Ioo 0 w)
    (hs : 0 ≤ s) (le : s ≤ x) {G : Obs} (hg : LinearWeight G) (zero : G nil = 0)
    {B : Six} (j : JoinedSix s (T x) (extraTest G) B) :
    six blueCount (priced G) s (T x) =
      ((six blueCount G s (T x)).scale chosen.x).plus (B.scale (T x)) := by
  simp only [six,initial,Six.plus,Six.scale,Six.mk.injEq]
  have k {M : Obs} := h.test_sum hx hg zero (M := M)
  exact ⟨k (small_iso hx.1.le nil) j.empty,k (small_iso hx.1.le leaf) j.single,
    k (small_marker hs le) j.val,k (small_strip hs le leaf) j.l,
    k (small_strip hs le twig) j.tree,k (small_strip hs le two) j.ll⟩

end
end Domino.Motif.Eight
