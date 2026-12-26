module

public import Growth1324.Lower.Analytic.Labels.Equations.LabelSplit

/-! # The exact and censored equations for actual six-vectors -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section


open Finset Checker.Direct.Cuts

variable {s t x w : ℝ} {T Y : ℝ → ℝ}

def sumSix {ι : Type} (I : Finset ι) (V : ι → Six) :=
  unpack (∑ i ∈ I, pack (V i))

theorem joined_finset {ι : Type} {I : Finset ι}
    {P : ι → Forest → Forest → ℝ} {V : ι → Six}
    (h : ∀ i ∈ I, JoinedSix s t (P i) (V i)) :
    JoinedSix s t (∑ i ∈ I, P i) (sumSix I V) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [sumSix,sum_empty]
    constructor <;> unfold joined <;> simp [unpack]
  | @insert i I hi ih =>
    simp only [sumSix,sum_insert hi]
    exact (h i (mem_insert_self i I)).add (ih (fun j hj ↦ h j (mem_insert_of_mem hj)))

def priced (G : Obs) (a : Forest) := chosen.blue a * G a

def stateA (k : Option ℕ) (c : Bool) (u : Forest) := six allCount (labelObs k c u)

def stateW (k : Option ℕ) (c : Bool) (u : Forest) := six blueCount (labelObs k c u)

def stateK (k : Option ℕ) (c : Bool) (u : Forest) := six blueCount (priced (labelObs k c u))

theorem exact_join (k : Option ℕ) (a c : Forest) :
    fromList (labelObs k false (node c a)) =
      outer (labelObs k false a) (priced (uEvent false c)) := by
  funext r q
  rw [fromList,label_last,outer,priced]
  ring

theorem promoted_join (k : Option ℕ) {u : Forest} (hu : u ≠ nil) :
    fromList (labelObs k true u) = fromList (labelObs k false u) +
      outer (labelObs k true u) chosen.blue +
      ∑ p ∈ (splits u).toFinset, outer (labelObs k false p.2) (priced (uEvent true p.1)) := by
  funext r q
  simp only [fromList,label_promoted k hu,Pi.add_apply,Finset.sum_apply,outer,priced,
    mul_add,mul_sum]
  congr 1
  · ring
  refine sum_congr rfl fun _ _ ↦ ?_
  ring

theorem Regular.label_product (h : Regular T Y w) (hx : x ∈ Ioo 0 w)
    (hs : 0 ≤ s) (le : s ≤ x) (k : Option ℕ) (a c : Forest) :
    JoinedSix s (T x) (fromList (labelObs k false (node c a)))
      ((stateA k false a s (T x)).cat (stateK none false c s (T x))) := by
  rw [exact_join]
  exact h.product hx hs le (label_weight k false a) (label_weight none false c).blue
/-- On the regular interior for `0 ≤ s ≤ x`, split a nonempty exact label into its remaining forest and the last tree to compute `stateW`. -/
theorem Regular.exact_state (h : Regular T Y w) (hx : x ∈ Ioo 0 w)
    (hs : 0 ≤ s) (le : s ≤ x) (k : Option ℕ) (a c : Forest) :
    stateW k false (node c a) s (T x) = Six.withStart 0 (T x)
      ((stateA k false a s (T x)).cat (stateK none false c s (T x))) := by
  have p := (h.label_product hx hs le k a c).finish
  rw [label_nil k false (show node c a ≠ nil by simp)] at p
  exact p

def inside (k : Option ℕ) (s t : ℝ) (p : Forest × Forest) :=
  (stateA k false p.2 s t).cat (stateK none true p.1 s t)

theorem Regular.promoted_state (h : Regular T Y w) (hx : x ∈ Ioo 0 w)
    (hs : 0 ≤ s) (le : s ≤ x) (k : Option ℕ) {u : Forest} (hu : u ≠ nil) :
    stateW k true u s (T x) = (stateW k false u s (T x)).plus
      (Six.withStart 0 (T x)
        (((stateA k true u s (T x)).cat (six blueCount chosen.blue s (T x))).plus
          (sumSix (splits u).toFinset (inside k s (T x))))) := by
  have m := h.product hx hs le (label_weight k true u) weight_blue
  have n := joined_finset (I := (splits u).toFinset)
    (P := fun p ↦ outer (labelObs k false p.2) (priced (uEvent true p.1)))
    (V := inside k s (T x))
    (fun p _ ↦ h.product hx hs le (label_weight k false p.2)
      (label_weight none true p.1).blue)
  cases u with
  | nil => contradiction
  | node c a =>
    have g := ((h.label_product hx hs le k a c).add m).add n
    rw [← promoted_join k hu] at g
    have e := g.finish
    rw [label_nil k true hu] at e
    rw [stateW,e,h.exact_state hx hs le k a c]
    simp only [stateA,Six.withStart,Six.plus,Six.mk.injEq]
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring

end
end Domino.Motif.Eight
