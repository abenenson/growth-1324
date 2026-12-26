module

public import Growth1324.Lower.Analytic.Branch.SmallBlueForests

/-! # The weighted child-list equation

`Regular.weighted_list` separates last-tree supplements from exact lists.
The exact two leaves use a single free cut. The size-two tree uses
two independent red runs.
-/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights
noncomputable section

variable {s t x w : ℝ} {T Y : ℝ → ℝ} {G L M : Obs} {A B C : Six}

theorem JoinedSix.right_add
    (h : JoinedSix s t (outer G L) (A.cat B))
    (k : JoinedSix s t (outer G M) (A.cat C)) :
    JoinedSix s t (outer G (L+M)) (A.cat (B.plus C)) := by
  have e : outer G (L+M) = outer G L + outer G M := by
    funext a b
    simp [outer, mul_add]
  have r : A.cat (B.plus C) = (A.cat B).plus (A.cat C) := by
    simp only [Six.cat, Six.plus, Six.mk.injEq]
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring
  rw [e,r]
  exact h.add k

theorem JoinedSix.right_scale
    (h : JoinedSix s t (outer G L) (A.cat B)) (c : ℝ) :
    JoinedSix s t (outer G (c • L)) (A.cat (B.scale c)) := by
  have e : outer G (c • L) = c • outer G L := by
    funext a b
    simp [outer, mul_left_comm]
  have r : A.cat (B.scale c) = (A.cat B).scale c := by
    simp only [Six.cat, Six.scale, Six.mk.injEq]
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring
  rw [e,r]
  exact h.scale c

/-- Four last-tree corrections inside the new root. -/
def lastExtra : Obs :=
  chosen.j • iso nil + (chosen.e*chosen.y) • iso leaf +
    (chosen.h*chosen.c) • iso twig + (chosen.b*chosen.d) • iso two

def wholeExtra : Forest → Forest → ℝ :=
  outer (iso nil) (chosen.a • iso nil + (chosen.i*chosen.y) • iso leaf) +
    outer (iso leaf) (chosen.o • iso nil)

private theorem one_test (a b : Forest) (z : ℝ) :
    chosen.blue a * (if a = b then z else 0) = (z*chosen.blue b) * iso b a := by
  by_cases e : a = b <;> simp [iso, e, mul_comm]

private theorem two_tests (a b c d : Forest) (z : ℝ) :
    chosen.blue c * (if c = d ∧ a = b then z else 0) =
      iso b a * (z*chosen.blue d * iso d c) := by
  by_cases e : c = d <;> by_cases l : a = b <;> simp [iso, e, l, mul_comm]

theorem weighted_split :
    fromList chosen.blue =
      outer (fun _ ↦ 1) (chosen.x • chosen.blue + lastExtra) + wholeExtra := by
  funext a b
  have v : chosen.blue nil = 1 := rfl
  simp only [fromList, price_split, wholeExtra, outer, lastExtra, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, mul_add, one_test, two_tests, v, price_leaf, price_twig,
    price_two, one_mul, mul_one]
  ring

/-- The finite right factor for the last-tree corrections. -/
def lastSix (s t : ℝ) :=
  (((unitSix.scale chosen.j).plus ((leafSix s t).scale (chosen.e*chosen.y))).plus
    ((twigSix s t).scale (chosen.h*chosen.c))).plus ((twoSix s t).scale (chosen.b*chosen.d))

/-- The entire list is a singleton leaf, a size-two tree, or two leaves. -/
def wholeSix (s t : ℝ) :=
  ((pureSix s t).cat ((unitSix.scale chosen.a).plus
    ((leafSix s t).scale (chosen.i*chosen.y)))).plus
    ((oneSix s t).cat (unitSix.scale chosen.o))

/-- Child-list state before the last blue root is added. -/
def childStep (s t : ℝ) (A Q : Six) :=
  Six.withStart 1 t ((A.cat ((Q.scale chosen.x).plus (lastSix s t))).plus (wholeSix s t))

/-- Actual child-list coefficients solve the weighted equation. -/
theorem Regular.weighted_list (h : Regular T Y w) (hx : x ∈ Set.Ioo 0 w)
    (hs : 0 < s) (le : s ≤ x) (sm : s ≤ 1) (hu : T x < 1/5) :
    six blueCount chosen.blue s (T x) = childStep s (T x)
      (six allCount (fun _ ↦ 1) s (T x)) (six blueCount chosen.blue s (T x)) := by
  obtain ⟨a,b,c,d,e⟩ := h.small_shapes hx hs le sm hu
  have r (G : Obs) (hg : LinearWeight G) (u : Forest) :=
    h.product hx hs.le le hg (weight_iso u)
  have p := h.product hx hs.le le weight_one weight_blue
  have j := r _ weight_one nil
  have l := r _ weight_one leaf
  have m := r _ weight_one twig
  have o := r _ weight_one two
  rw [blank_six] at j
  rw [b] at l
  rw [d] at m
  rw [e] at o
  have z := (((j.right_scale chosen.j).right_add
    (l.right_scale (chosen.e*chosen.y))).right_add
    (m.right_scale (chosen.h*chosen.c))).right_add (o.right_scale (chosen.b*chosen.d))
  have f := r _ (weight_iso nil) nil
  have g := r _ (weight_iso nil) leaf
  have i := r _ (weight_iso leaf) nil
  rw [a, blank_six] at f
  rw [a, b] at g
  rw [c, blank_six] at i
  have v := ((f.right_scale chosen.a).right_add (g.right_scale (chosen.i*chosen.y))).add
    (i.right_scale chosen.o)
  unfold childStep
  apply JoinedSix.finish
  rw [weighted_split]
  exact ((p.right_scale chosen.x).right_add z).add v

end
end Domino.Motif.Eight
