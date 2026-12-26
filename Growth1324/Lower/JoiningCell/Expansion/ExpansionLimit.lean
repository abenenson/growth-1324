module

public import Growth1324.Lower.JoiningCell.Expansion.FiniteExpansion

/-! # Uniqueness on the domain used by forest cuts

Only the second profile must end at a root boundary. The first one
may be a dangling prefix. The limit at the empty pair selects the
smaller root by comparison with the triangular solution.
-/
@[expose] public section
namespace Domino.Checker.Direct.Values
open Finset Filter Topology
noncomputable section

variable {g n : ℕ} {r : ℝ} {a b : Code} {u w : Values}

def Same (u w : Values) (a b : Code) :=
  u.total a b = w.total a b ∧ u.last a b = w.last a b

def Before (u w : Values) (n : ℕ) :=
  ∀ a b, a.length + b.length < n → Normal a → Whole b → u.Same w a b

private theorem rest_eq (e : Before u w n) (ha : Normal a) (hb : Whole b)
    (hn : a.length+b.length ≤ n) : u.rest a b = w.rest a b := by
  refine sum_congr rfl fun i hi ↦ sum_congr rfl fun v hv ↦ ?_
  simp only [mem_range] at hi hv
  unfold product
  dsimp only
  split
  · rfl
  · rename_i hc
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hc
    have left := e _ _ (by rw [List.length_take,length_part]; omega)
      (ha.take i) (hb.drop (i := v) (by omega))
    have right := e _ _ (by rw [length_part,length_part]; omega)
      (normal_part a (max i (a.length-width a a.length)) a.length)
      (whole_child b (j := v) (by omega))
    rw [left.2,right.1]

theorem Fixed.base (f : w.Fixed g) :
    w.total [] [] = unit + w.total [] [] * w.total [] [] / g ∧
    w.last [] [] = w.total [] [] := by
  have h := f _ _ whole_nil.1 whole_nil
  exact ⟨h.1,h.2.trans h.1.symm⟩

theorem Fixed.nil (f : w.Fixed g) (hb : Whole b) :
    w.total [] b = w.total b [] ∧ w.last [] b = w.total b [] := by
  by_cases e : b = []
  · subst b
    exact ⟨rfl,f.base.2⟩
  simpa only [expand,edge,ite_true,ite_eq_right e] using f _ _ whole_nil.1 hb

theorem Fixed.case_eq (f : w.Fixed g) (hr : SmallRoot g r) (init : w.total [] [] = r)
    (ha : Normal a) (ne : a ≠ []) (hb : Whole b) :
    w.total a b = w.total (prev a) b + w.last a b ∧ w.last a b = w.step g r a b := by
  have hh := f a b ha hb
  simp only [expand,ite_eq_right ne] at hh
  have ht : w.total a b = w.total (prev a) b + w.last a b := by rw [hh.2,← hh.1]
  refine ⟨ht,?_⟩
  have hg : 0 < (g:ℝ) := by linarith [hr.pos,hr.small]
  have h := (eq_div_iff hg.ne').mp hh.2
  rw [raw_eq init (f.base.2.trans init) ha ne hb,ht] at h
  rw [step_as_sum,divisor]
  by_cases e : width a a.length = a.length
  · simp only [e,beq_self_eq_true,ite_true] at h ⊢
    rw [eq_div_iff (by linarith [hr.small] : (g:ℝ)-(r+r) ≠ 0)]
    linarith
  · simp only [beq_iff_eq,e,ite_false] at h ⊢
    rw [eq_div_iff (by linarith [hr.pos,hr.small] : (g:ℝ)-r ≠ 0)]
    linarith

private theorem rigid_aux (f : u.Fixed g) (hr : SmallRoot g r) (init : u.total [] [] = r)
    (law : Recurrence w g r) (e : Before u w n)
    (ha : Normal a) (ne : a ≠ []) (hb : Whole b) (hn : a.length + b.length ≤ n) :
    Same u w a b := by
  have h := f.case_eq hr init ha ne hb
  have hp := (e (prev a) b (by have := prev_short ne; omega) (ha.take _) hb).1
  have hl : u.last a b = w.last a b := by
    rw [h.2,law.diff _ _ ne,step_as_sum,step_as_sum,rest_eq e ha hb hn,hp]
  exact ⟨by rw [h.1,law.accum _ _ ne,hp,hl],hl⟩

theorem Fixed.rigid (f : u.Fixed g) (hr : SmallRoot g r) (init : u.total [] [] = r)
    (law : Recurrence w g r) (ha : Normal a) (hb : Whole b) : Same u w a b := by
  suffices ∀ n, Before u w n from this _ a b (Nat.lt_succ_self _) ha hb
  intro n
  induction n with
  | zero => exact fun _ _ h ↦ False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    intro x y hn hx hy
    by_cases ne : x = []
    · subst x
      have e : u.total y [] = w.total y [] := by
        by_cases hy' : y = []
        · subst y
          exact init.trans law.init.symm
        exact (rigid_aux f hr init law ih hy.1 hy' whole_nil (by simp at hn ⊢; omega)).1
      exact ⟨(f.nil hy).1.trans (e.trans (law.flip y).symm),
        (f.nil hy).2.trans (e.trans ((law.null y).trans (law.flip y)).symm)⟩
    exact rigid_aux f hr init law ih hx ne hy (by omega)

theorem empty_limit (hr : SmallRoot g r) : (limit g).total [] [] = r := by
  have le : (limit g).total [] [] ≤ r := by
    refine le_of_tendsto (converge hr _ _ whole_nil.1 whole_nil).1
      (Eventually.of_forall fun i ↦ ?_)
    exact (level_bound hr i _ _ whole_nil.1 whole_nil).1.trans_eq (solves g r).init
  have hg : 0 < (g:ℝ) := by linarith [hr.pos,hr.small]
  have h := (limit_fixed hr).base.1
  have q := (eq_div_iff hg.ne').mp (sub_eq_iff_eq_add'.mpr h)
  have q' := (eq_div_iff hg.ne').mp (sub_eq_iff_eq_add'.mpr hr.eqn)
  refine le.antisymm ?_
  by_contra! lt
  nlinarith only [q,q',mul_pos (sub_pos.mpr lt)
    (show 0 < (g:ℝ)-r-(limit g).total [] [] by linarith [hr.small])]
/-- For a small root, both finite expansion entries converge to the triangular solution on normal first and whole second profiles. -/
theorem level_tendsto (hr : SmallRoot g r) : Converges (level g) (solution g r) := by
  intro a b ha hb
  have e := (limit_fixed hr).rigid hr (empty_limit hr) (solves g r) ha hb
  rw [← e.1,← e.2]
  exact converge hr a b ha hb

end
end Domino.Checker.Direct.Values
