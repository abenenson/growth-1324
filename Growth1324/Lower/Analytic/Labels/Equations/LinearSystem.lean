module

public import Growth1324.Lower.Analytic.Labels.Equations.ParentEquations

/-! # Separate the two label recurrences into a common linear system -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section


open Finset

def zeroSix : Six := ⟨0,0,0,0,0,0⟩

def feedbackBlock (k : Option ℕ) (s t : ℝ) :=
  match k with
  | none => (pureSix s t).scale t
  | some _ => zeroSix

def otherCuts (k : Option ℕ) (u : Forest) :=
  match k with
  | none => (splits u).toFinset.erase (u,nil)
  | some _ => (splits u).toFinset

/-- The promoted U labels are smaller for `none`. For `some d` the sum also includes the full U label. -/
def sourceVector (k : Option ℕ) (a c : Forest) (s t : ℝ) :=
  let u := node c a
  let r := feedbackBlock k s t
  let h := (knownVector k a c s t).scale t
  ((stateW k false u s t).plus
    ((sumSix (otherCuts k u) (inside k s t)).scale t)).plus (r.cat h)

/-- Inputs Q and Z already include the factor t. -/
def transfer (Q R Z B A W : Six) :=
  (B.plus (A.cat Q)).plus (R.cat ((W.scale chosen.x).plus (A.cat Z)))

theorem sum_erase {ι : Type} [DecidableEq ι] {I : Finset ι} {i : ι} (hi : i ∈ I)
    (V : ι → Six) :
    sumSix I V = (V i).plus (sumSix (I.erase i) V) := by
  unfold sumSix
  rw [← add_sum_erase I _ hi]
  rfl

theorem nil_test : labelObs none false nil = iso nil := by
  funext f
  have e : nil = f.mirror ↔ f = nil := by
    constructor
    · intro h
      simpa [Forest.mirror] using (congrArg Forest.mirror h).symm
    intro h
    rw [h]
    rfl
  simp [labelObs,uEvent,Rates.exactMark,iso,e]

theorem transfer_U {A W K S H Y P Q Z : Six} {t : ℝ}
    (h : K = (W.scale chosen.x).plus (((A.cat Z).plus H).scale t))
    (j : W = S.plus (Six.withStart 0 t ((A.cat Q).plus ((P.cat K).plus Y)))) :
    W = transfer (Q.scale t) (P.scale t) (Z.scale t)
      ((S.plus (Y.scale t)).plus ((P.scale t).cat (H.scale t))) A W := by
  rw [h] at j
  refine j.trans ?_
  simp only [transfer,Six.scale,Six.plus,Six.cat,Six.withStart,Six.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring

theorem transfer_V {A W S H Y Q Z : Six} {t : ℝ}
    (j : W = S.plus (Six.withStart 0 t ((A.cat Q).plus Y))) :
    W = transfer (Q.scale t) zeroSix (Z.scale t)
      ((S.plus (Y.scale t)).plus (zeroSix.cat (H.scale t))) A W := by
  refine j.trans ?_
  simp only [transfer,zeroSix,Six.scale,Six.plus,Six.cat,Six.withStart,Six.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring

variable {T Y : ℝ → ℝ} {x s w : ℝ}
/-- Under the interior and size bounds below, both kinds of promoted label satisfy the same transfer equation with feedback selected by `k`. -/
theorem Regular.transfer_eq (h : Regular T Y w) (hx : x ∈ Ioo 0 w)
    (hs : 0 < s) (le : s ≤ x) (sm : s ≤ 1) (hi : T x < 1/5)
    (k : Option ℕ) (a c : Forest) :
    stateW k true (node c a) s (T x) =
      transfer ((six blueCount chosen.blue s (T x)).scale (T x)) (feedbackBlock k s (T x))
        ((lastSix s (T x)).scale (T x)) (sourceVector k a c s (T x))
        (stateA k true (node c a) s (T x)) (stateW k true (node c a) s (T x)) := by
  have l := h.promoted_state hx hs.le le k (u := node c a) (by simp)
  cases k with
  | some d => exact transfer_V l
  | none =>
    have n : (node c a,nil) ∈ (splits (node c a)).toFinset := by simp [split_iff]
    have e : stateA none false nil s (T x) = pureSix s (T x) := by
      rw [stateA,nil_test]
      exact (h.small_shapes hx hs le sm hi).1
    rw [sum_erase n] at l
    simp only [inside,e] at l
    exact transfer_U (h.promoted_parent hx hs le sm hi none a c) l

theorem censor_nil (a : Forest) : Rates.censored nil a = 0 := by
  by_cases e : a = nil
  · rw [Rates.censored,dite_eq_left e]
  rw [Rates.censored,dite_eq_right e,ite_eq_right (Ne.symm e),zero_add,censor_nil (promote a)]
termination_by Checker.Direct.Cuts.nodes a
decreasing_by exact promote_lt e

theorem empty_promoted (s t : ℝ) : stateK none true nil s t = zeroSix := by
  have e : priced (labelObs none true nil) = 0 := by
    funext a
    simp [priced,labelObs,uEvent,censor_nil]
  rw [stateK,e]
  simp [six,initial,total,slice_apply,table,zeroSix]

theorem other_smaller {u l r : Forest} (h : (l,r) ∈ otherCuts none u) :
    Checker.Direct.Cuts.nodes l < Checker.Direct.Cuts.nodes u := by
  obtain ⟨ne,m⟩ := mem_erase.mp h
  have e := (split_iff u l r).mp (List.mem_toFinset.mp m)
  subst u
  cases r with
  | nil => simp at ne
  | node a b =>
    rw [Checker.Direct.Cuts.nodes_join,Checker.Direct.Cuts.nodes]
    omega

end
end Domino.Motif.Eight
