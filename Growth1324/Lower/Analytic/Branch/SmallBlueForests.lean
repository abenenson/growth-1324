module

public import Growth1324.Lower.Analytic.Branch.SingleBlue

/-! # Exact small blue forests in the six coordinates

`Regular.small_shapes` computes the contributions needed for both
last-tree and whole-list supplements.
-/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights
noncomputable section

variable {s t x w : ℝ} {T Y : ℝ → ℝ}

def Six.scale (c : ℝ) (A : Six) : Six :=
  ⟨c*A.empty, c*A.single, c*A.val, c*A.l, c*A.tree, c*A.ll⟩

def unitSix : Six := ⟨1,0,1,0,0,0⟩

theorem Six.cat_unit (A : Six) : A.cat unitSix = A := by
  simp [Six.cat, unitSix]

theorem JoinedSix.scale {P : Forest → Forest → ℝ} {A : Six} (h : JoinedSix s t P A) (c : ℝ) :
    JoinedSix s t (c • P) (A.scale c) := by
  have m {M : Obs} {a : ℝ} (e : HasSum (joined t P (onJoin M)) a) :
      HasSum (joined t (c • P) (onJoin M)) (c*a) := by
    apply (e.mul_left c).congr_fun
    intro z
    simp only [joined, Pi.smul_apply, smul_eq_mul]
    ring
  exact ⟨m h.empty, m h.single, m h.val, m h.l, m h.tree, m h.ll⟩

theorem blank_six (s t : ℝ) : six blueCount (iso nil) s t = unitSix := by
  have e : fromList (iso nil) = 0 := by
    funext a b
    simp [fromList, iso, grow_ne]
  have h : JoinedSix s t (fromList (iso nil)) (unitSix.scale 0) := by
    rw [e]
    constructor <;> unfold joined <;> simp [Six.scale]
  rw [h.finish]
  simp [Six.withStart, unitSix, iso, Six.scale]

theorem list_grow (a b : Forest) :
    fromList (iso (grow a b)) = chosen.blue b • outer (iso a) (iso b) := by
  funext c d
  have k : grow c d = grow a b ↔ c = a ∧ d = b :=
    ⟨grow_inj, fun h ↦ by rw [h.1,h.2]⟩
  simp only [fromList, iso, k, Pi.smul_apply, smul_eq_mul, outer]
  by_cases e : d = b <;> simp [e]

theorem Regular.small_blue (h : Regular T Y w) (hx : x ∈ Set.Ioo 0 w)
    (hs : 0 ≤ s) (le : s ≤ x) (a b : Forest) :
    six blueCount (iso (grow a b)) s (T x) =
      Six.withStart 0 (T x) (((six allCount (iso a) s (T x)).cat
        (six blueCount (iso b) s (T x))).scale (chosen.blue b)) := by
  have q := (h.product hx hs le (weight_iso a) (weight_iso b)).scale (chosen.blue b)
  rw [← list_grow] at q
  rw [q.finish, iso, ite_eq_right (Ne.symm (grow_ne a b))]

/-- Reconstruct the non-value coordinates by the red append equations. -/
def restore (t v : ℝ) (W : Six) : Six :=
  let l := W.l + t*v
  ⟨W.empty,W.single + t*W.empty,v,l,W.tree + t*chosen.y*l,W.ll + t*l⟩

theorem RedLaw.restore_eq {A W : Six} {b : ℝ} (h : RedLaw s t A W b) :
    A = restore t A.val W := by
  dsimp only [restore]
  rw [← h.single, ← h.empty, ← h.last, ← h.tree, ← h.two]

def pureSix (s t : ℝ) := restore t (pureValue s t) unitSix

def leafSix (s t : ℝ) := (pureSix s t).scale t

def oneSix (s t : ℝ) := restore t (t * cutValue s t) (leafSix s t)

def twigSix (s t : ℝ) := Six.withStart 0 t
  (((pureSix s t).cat (leafSix s t)).scale chosen.y)

def twoSix (s t : ℝ) := (oneSix s t).scale t

private theorem snoc_leaf (t : ℝ) (A : Six) :
    Six.withStart 0 t ((A.cat unitSix).scale (chosen.blue nil)) = A.scale t := by
  rw [Six.cat_unit]
  simp [Six.withStart, Six.scale, blue, Forest.mirror, Weights.price]

/-- Fixed blue forests keep their full weights at interior markers. -/
theorem Regular.small_shapes (h : Regular T Y w) (hx : x ∈ Set.Ioo 0 w)
    (hs : 0 < s) (le : s ≤ x) (sm : s ≤ 1) (hu : T x < 1/5) :
    six allCount (iso nil) s (T x) = pureSix s (T x) ∧
    six blueCount (iso leaf) s (T x) = leafSix s (T x) ∧
    six allCount (iso leaf) s (T x) = oneSix s (T x) ∧
    six blueCount (iso twig) s (T x) = twigSix s (T x) ∧
    six blueCount (iso two) s (T x) = twoSix s (T x) := by
  have a := (h.red (weight_iso nil) hx hs le).restore_eq
  rw [blank_six, h.pure_value hx hs.le le sm hu.le] at a
  have b := h.small_blue hx hs.le le nil nil
  rw [a, blank_six, snoc_leaf, show grow nil nil = leaf from rfl] at b
  change six blueCount (iso leaf) s (T x) = leafSix s (T x) at b
  have c := (h.red (weight_iso leaf) hx hs le).restore_eq
  rw [b, h.single_value hx hs.le le sm hu] at c
  have d := h.small_blue hx hs.le le nil leaf
  rw [a, b, price_leaf] at d
  have e := h.small_blue hx hs.le le leaf nil
  rw [c, blank_six, snoc_leaf] at e
  exact ⟨a,b,c,d,e⟩

end
end Domino.Motif.Eight
