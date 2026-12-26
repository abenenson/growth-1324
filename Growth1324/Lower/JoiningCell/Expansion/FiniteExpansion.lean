module

public import Growth1324.Lower.JoiningCell.Expansion.RootSplitting

/-! # Finite expansions of the joint connector

A round may remove the last unoccupied gap, swap an empty first
profile to the second coordinate, or expose a root and recurse on its
earlier siblings and children. The zero approximation has no terms.
-/
@[expose] public section
namespace Domino.Checker.Direct.Values
noncomputable section
open Finset Filter Topology

def Below (u w : Values) := ∀ a b, Normal a → Whole b →
  u.total a b ≤ w.total a b ∧ u.last a b ≤ w.last a b

def empty : Values := ⟨fun _ _ ↦ 0,fun _ _ ↦ 0⟩

def edge (w : Values) (g : ℕ) (b : Code) :=
  if b = [] then unit + w.total [] [] * w.total [] [] / g else w.total b []

def expand (w : Values) (g : ℕ) : Values where
  total a b := if a = [] then w.edge g b else w.total (prev a) b + w.raw a b / g
  last a b := if a = [] then w.edge g b else w.raw a b / g

def level (g : ℕ) : ℕ → Values
  | 0 => empty
  | n+1 => (level g n).expand g

variable {u w : Values} {g : ℕ} {r : ℝ} {a b : Code}

theorem raw_mono (hu : u.Positive) (hw : w.Positive) (h : u.Below w)
    (ha : Normal a) (hb : Whole b) : u.raw a b ≤ w.raw a b := by
  refine sum_le_sum fun i _ ↦ sum_le_sum fun j hj ↦ ?_
  have hj' : j ≤ b.length := Nat.lt_succ_iff.mp (mem_range.mp hj)
  exact mul_le_mul (h _ _ (ha.take i) (hb.drop hj')).2
    (h _ _ (normal_part _ _ _) (whole_child b hj')).1 (hu _ _).1 (hw _ _).2

theorem expand_mono (hu : u.Positive) (hw : w.Positive) (h : u.Below w) :
    (u.expand g).Below (w.expand g) := by
  intro a b ha hb
  simp only [expand]
  split
  · suffices u.edge g b ≤ w.edge g b from ⟨this,this⟩
    unfold edge
    split
    · exact add_le_add_right (div_le_div_of_nonneg_right
        (mul_self_le_mul_self (hu _ _).1 (h _ _ whole_nil.1 whole_nil).1) (Nat.cast_nonneg _)) _
    · exact (h _ _ hb.1 whole_nil).1
  · have e := div_le_div_of_nonneg_right (raw_mono hu hw h ha hb) (Nat.cast_nonneg g)
    exact ⟨add_le_add (h _ _ (ha.take _) hb).1 e,e⟩

theorem expand_pos (h : w.Positive) : (w.expand g).Positive := by
  intro a b
  simp only [expand]
  split
  · suffices 0 ≤ w.edge g b from ⟨this,this⟩
    unfold edge
    split
    · exact add_nonneg unit_pos.le (div_nonneg (mul_self_nonneg _) (Nat.cast_nonneg _))
    · exact (h _ _).1
  · have e : 0 ≤ w.raw a b / g := div_nonneg (sum_nonneg fun _ _ ↦
      sum_nonneg fun _ _ ↦ mul_nonneg (h _ _).2 (h _ _).1) (Nat.cast_nonneg _)
    exact ⟨add_nonneg (h _ _).1 e,e⟩

theorem level_pos (g n : ℕ) : (level g n).Positive := by
  induction n with
  | zero => exact fun _ _ ↦ ⟨le_rfl,le_rfl⟩
  | succ n ih => exact expand_pos ih

theorem level_mono (g n : ℕ) : (level g n).Below (level g (n+1)) := by
  induction n with
  | zero => exact fun a b _ _ ↦ level_pos g 1 a b
  | succ n ih => exact expand_mono (level_pos g _) (level_pos g _) ih

def Fixed (w : Values) (g : ℕ) := ∀ a b, Normal a → Whole b →
  w.total a b = (w.expand g).total a b ∧ w.last a b = (w.expand g).last a b

theorem solved (h : Recurrence w g r) (hr : SmallRoot g r) : w.Fixed g := by
  intro a b ha hb
  by_cases hx : a = []
  · subst a
    simp only [expand,ite_true,h.null,edge]
    split
    · subst b
      rw [h.init]
      exact ⟨hr.eqn,hr.eqn⟩
    exact ⟨h.flip _,h.flip _⟩
  have hg : 0 < (g:ℝ) := by linarith [hr.pos,hr.small]
  have he := (eq_div_iff hg.ne').mpr (split_root h hr ha hx hb)
  simp only [expand,ite_eq_right hx,← he,h.accum a b hx,and_self]

theorem level_bound (hr : SmallRoot g r) (n : ℕ) :
    (level g n).Below (solution g r) := by
  induction n with
  | zero => exact fun a b _ _ ↦ positive hr a b
  | succ n ih =>
    intro a b ha hb
    have he := solved (solves g r) hr a b ha hb
    rw [he.1,he.2]
    exact expand_mono (g := g) (level_pos g n) (positive hr) ih a b ha hb

def limit (g : ℕ) : Values where
  total a b := ⨆ n, (level g n).total a b
  last a b := ⨆ n, (level g n).last a b

def Converges (f : ℕ → Values) (w : Values) := ∀ a b, Normal a → Whole b →
  Tendsto (fun n ↦ (f n).total a b) atTop (𝓝 (w.total a b)) ∧
  Tendsto (fun n ↦ (f n).last a b) atTop (𝓝 (w.last a b))

theorem converge (hr : SmallRoot g r) : Converges (level g) (limit g) := by
  intro a b ha hb
  have bound (n : ℕ) := level_bound hr n a b ha hb
  have mono (n : ℕ) := level_mono g n a b ha hb
  constructor
  · exact tendsto_atTop_ciSup (monotone_nat_of_le_succ fun i ↦ (mono i).1)
      ⟨_,fun _ ⟨i,hi⟩ ↦ hi.symm.trans_le (bound i).1⟩
  · exact tendsto_atTop_ciSup (monotone_nat_of_le_succ fun i ↦ (mono i).2)
      ⟨_,fun _ ⟨i,hi⟩ ↦ hi.symm.trans_le (bound i).2⟩

theorem Converges.raw_limit {f : ℕ → Values} (hf : Converges f w)
    (ha : Normal a) (hb : Whole b) :
    Tendsto (fun n ↦ (f n).raw a b) atTop (𝓝 (w.raw a b)) := by
  refine tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j hj ↦ ?_
  have hj' : j ≤ b.length := Nat.lt_succ_iff.mp (mem_range.mp hj)
  exact (hf _ _ (ha.take i) (hb.drop hj')).2.mul
    (hf _ _ (normal_part _ _ _) (whole_child b hj')).1

theorem Converges.expand_limit {f : ℕ → Values} (hf : Converges f w) (g : ℕ) :
    Converges (fun n ↦ (f n).expand g) (w.expand g) := by
  intro a b ha hb
  by_cases hx : a = []
  · simp only [expand,hx,ite_true,and_self,edge]
    by_cases he : b = []
    · simp only [he,ite_true]
      have h := (hf _ _ whole_nil.1 whole_nil).1
      exact tendsto_const_nhds.add ((h.mul h).div_const _)
    · simp only [ite_eq_right he]
      exact (hf _ _ hb.1 whole_nil).1
  · simp only [expand,ite_eq_right hx]
    have h := (hf.raw_limit ha hb).div_const (g:ℝ)
    exact ⟨(hf _ _ (ha.take _) hb).1.add h,h⟩

theorem limit_fixed (hr : SmallRoot g r) : (limit g).Fixed g := by
  intro a b ha hb
  have h := converge hr a b ha hb
  have e := (converge hr).expand_limit g a b ha hb
  exact ⟨tendsto_nhds_unique (h.1.comp (tendsto_add_atTop_nat 1)) e.1,
    tendsto_nhds_unique (h.2.comp (tendsto_add_atTop_nat 1)) e.2⟩

end
end Domino.Checker.Direct.Values
