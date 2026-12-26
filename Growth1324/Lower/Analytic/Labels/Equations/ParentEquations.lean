module

public import Growth1324.Lower.Analytic.Labels.Equations.SiblingTests

/-! # Weighted parent equations for both kinds of sibling labels -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section


open Finset

def endTest (k : Option ℕ) (a c : Forest) :=
  outer (labelObs k false a) (lastObs (lastPrices (uEvent false c)))

def cutTest (k : Option ℕ) (p : Forest × Forest) :=
  outer (labelObs k false p.2) (lastObs (lastPrices (uEvent true p.1)))

theorem exact_test (k : Option ℕ) (a c : Forest) :
    extraTest (labelObs k false (node c a)) =
      endTest k a c + wholeObs (wholePrices (labelObs k false (node c a))) := by
  funext r q
  rw [extraTest,Pi.add_apply,Pi.add_apply,whole_probe,endTest,outer,last_probe,label_last]
  ring

theorem promoted_test (k : Option ℕ) (a c : Forest) :
    extraTest (labelObs k true (node c a)) =
      outer (labelObs k true (node c a)) lastExtra +
      (endTest k a c + (∑ p ∈ (splits (node c a)).toFinset, cutTest k p) +
        wholeObs (wholePrices (labelObs k true (node c a)))) := by
  have h : node c a ≠ nil := by simp
  funext r q
  simp only [extraTest,Pi.add_apply,Finset.sum_apply,whole_probe,endTest,cutTest,outer,last_probe]
  rw [add_mul,label_promoted k h,label_last,mul_add,mul_add,mul_sum]
  have e : (∑ p ∈ (splits (node c a)).toFinset,
      lastExtra q * (labelObs k false p.2 r * uEvent true p.1 q)) =
      ∑ p ∈ (splits (node c a)).toFinset,
        labelObs k false p.2 r * (lastExtra q * uEvent true p.1 q) := by
    refine sum_congr rfl fun p _ ↦ ?_
    ring
  rw [e]
  ring

def endVector (k : Option ℕ) (a c : Forest) (s t : ℝ) :=
  (stateA k false a s t).cat (lastLocal (lastPrices (uEvent false c)) s t)

def cutVector (k : Option ℕ) (s t : ℝ) (p : Forest × Forest) :=
  (stateA k false p.2 s t).cat (lastLocal (lastPrices (uEvent true p.1)) s t)

def knownVector (k : Option ℕ) (a c : Forest) (s t : ℝ) :=
  ((endVector k a c s t).plus
    (sumSix (splits (node c a)).toFinset (cutVector k s t))).plus
    (wholeLocal (wholePrices (labelObs k true (node c a))) s t)

variable {T Y : ℝ → ℝ} {x s w : ℝ}
/-- Under the stated bounds the exact parent vector adds the last-tree and whole-list corrections to the scaled last-blue state. -/
theorem Regular.exact_parent (h : Regular T Y w) (hx : x ∈ Ioo 0 w)
    (hs : 0 < s) (le : s ≤ x) (sm : s ≤ 1) (hi : T x < 1/5)
    (k : Option ℕ) (a c : Forest) :
    stateK k false (node c a) s (T x) =
      ((stateW k false (node c a) s (T x)).scale chosen.x).plus
        (((endVector k a c s (T x)).plus
          (wholeLocal (wholePrices (labelObs k false (node c a))) s (T x))).scale (T x)) := by
  refine h.priced_split hx hs.le le (label_weight _ _ _) (label_nil _ _ (by simp)) ?_
  rw [exact_test]
  exact (h.last_test hx hs le sm hi (label_weight k false a) _).add (h.whole_test hx hs le sm hi _)
/-- Under the stated bounds the promoted parent vector uses the scaled last-blue state, feedback through `lastSix` and the correction `knownVector`. -/
theorem Regular.promoted_parent (h : Regular T Y w) (hx : x ∈ Ioo 0 w)
    (hs : 0 < s) (le : s ≤ x) (sm : s ≤ 1) (hi : T x < 1/5)
    (k : Option ℕ) (a c : Forest) :
    stateK k true (node c a) s (T x) =
      ((stateW k true (node c a) s (T x)).scale chosen.x).plus
        ((((stateA k true (node c a) s (T x)).cat (lastSix s (T x))).plus
          (knownVector k a c s (T x))).scale (T x)) := by
  refine h.priced_split hx hs.le le (label_weight _ _ _) (label_nil _ _ (by simp)) ?_
  rw [promoted_test]
  have g := h.last_test hx hs le sm hi (label_weight k true (node c a)) chosen
  have l := h.last_test hx hs le sm hi (label_weight k false a) (lastPrices (uEvent false c))
  have v := joined_finset (I := (splits (node c a)).toFinset) (P := cutTest k)
    (V := cutVector k s (T x)) fun p _ ↦
      h.last_test hx hs le sm hi (label_weight k false p.2) (lastPrices (uEvent true p.1))
  exact g.add ((l.add v).add (h.whole_test hx hs le sm hi _))

end
end Domino.Motif.Eight
