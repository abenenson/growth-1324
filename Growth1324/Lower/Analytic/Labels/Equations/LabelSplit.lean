module

public import Growth1324.Lower.Analytic.Labels.Equations.Events

/-! # Exact and promoted sibling labels under the last-blue split -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Set
noncomputable section


open Finset Checker.Direct.Cuts

/-- A promotion cannot enter the second forest until the first has
been exhausted. Every nonempty first remainder gives one valid split. -/
theorem censor_join (u a b : Forest) :
    Rates.censored u (a.join b) = Rates.censored u b +
      ∑ p ∈ (splits u).toFinset, Rates.exactMark p.2 b * Rates.censored p.1 a := by
  by_cases h : a = nil
  · subst a
    simp [Rates.censored.eq_1 _ nil,join]
  have j : a.join b ≠ nil := by cases a <;> simp_all [join]
  have e : promote (a.join b) = (promote a).join b := by
    cases a with
    | nil => contradiction
    | node c f => simp [promote,join,join_assoc]
  have m : (∑ p ∈ (splits u).toFinset, Rates.exactMark p.2 b *
      (if p.1 = a then (1:ℝ) else 0)) = if u = a.join b then 1 else 0 := by
    by_cases r : u = a.join b
    · rw [sum_eq_single_of_mem (a,b) (by simp [split_iff,r])]
      · simp [Rates.exactMark,r]
      rintro ⟨c,d⟩ _ ne
      by_cases g : d = b
      · subst d
        simp [show c ≠ a from fun he ↦ ne (by rw [he])]
      simp [Rates.exactMark,g]
    rw [ite_eq_right r]
    refine sum_eq_zero ?_
    rintro ⟨c,d⟩ hp
    have ne : u = c.join d := ((split_iff u c d).mp (List.mem_toFinset.mp hp)).symm
    by_cases g : d = b
    · subst d
      simp [show c ≠ a from fun he ↦ r (by rw [← he,← ne])]
    simp [Rates.exactMark,g]
  rw [Rates.censored.eq_1 u (a.join b),dite_eq_right j,e,censor_join u (promote a) b]
  simp_rw [Rates.censored.eq_1 _ a,dite_eq_right h,mul_add,sum_add_distrib,m]
  ring
termination_by nodes a
decreasing_by exact promote_lt h

theorem u_last (a c r q : Forest) :
    uEvent false (node c a) (grow r q) = uEvent false a r * uEvent false c q := by
  simp only [uEvent,Rates.exactMark,grow_mirror,node.injEq]
  by_cases h : c = q.mirror <;> simp [h]

theorem u_promoted (u r q : Forest) :
    uEvent true u (grow r q) = uEvent false u (grow r q) + uEvent true u r +
      ∑ p ∈ (splits u).toFinset, uEvent false p.2 r * uEvent true p.1 q := by
  simp only [uEvent,grow_mirror,ite_true,Bool.false_eq_true,ite_false,Rates.exactMark]
  rw [Rates.censored.eq_1 u (node _ _),dite_eq_right (by simp),promote,censor_join,← add_assoc]
  rfl

/-- No distinguished root gives U. A depth gives V. Labels here are in
red order, so the first tree of a label is last in the original list. -/
def labelObs (k : Option ℕ) (c : Bool) (u : Forest) : Obs :=
  match k with
  | none => uEvent c u
  | some d => vEvent c u d

theorem label_weight (k : Option ℕ) (c : Bool) (u : Forest) :
    LinearWeight (labelObs k c u) := by
  cases k with
  | none =>
    exact cut_weight (fun a ↦ ⟨(u_range c u a).1,(u_range c u a).2.trans (cutCount_one a)⟩)
  | some d => exact cut_weight (v_range c u d)

theorem label_nil (k : Option ℕ) (c : Bool) {u : Forest} (hu : u ≠ nil) :
    labelObs k c u nil = 0 := by
  cases k with
  | none =>
    cases c <;> simp [labelObs,uEvent,Rates.exactMark,Forest.mirror,hu,Rates.censored.eq_1 _ nil]
  | some d => rfl

theorem label_last (k : Option ℕ) (a c r q : Forest) :
    labelObs k false (node c a) (grow r q) = labelObs k false a r * uEvent false c q := by
  cases k with
  | none => exact u_last _ _ _ _
  | some d =>
    change vEvent false _ d _ = vEvent false _ d _ * _
    induction r with
    | nil =>
      simp [grow,join,vEvent,uEvent,Rates.exactMark,Forest.mirror]
    | node p r _ ih =>
      change vEvent false _ d (node p (grow r q)) = _
      rw [vEvent,ih,u_last,vEvent]
      split <;> ring

theorem label_promoted (k : Option ℕ) {u : Forest} (hu : u ≠ nil) (r q : Forest) :
    labelObs k true u (grow r q) = labelObs k false u (grow r q) + labelObs k true u r +
      ∑ p ∈ (splits u).toFinset, labelObs k false p.2 r * uEvent true p.1 q := by
  cases k with
  | none => exact u_promoted _ _ _
  | some d =>
    simp only [labelObs]
    induction r with
    | nil =>
      simp [grow,join,vEvent,uEvent,Forest.mirror,Rates.censored.eq_1 _ nil,Rates.exactMark,hu]
    | node p r _ ih =>
      have e : grow (node p r) q = node p (grow r q) := rfl
      simp only [e,vEvent,ih,u_promoted,add_mul,sum_add_distrib]
      by_cases h : d ≤ lastDepth p <;> simp only [h,ite_true,ite_false,zero_mul,sum_const_zero]
        <;> ring

end
end Domino.Motif.Eight
