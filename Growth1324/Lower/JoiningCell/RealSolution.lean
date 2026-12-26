module

public import Growth1324.Lower.JoiningCell.Products
public import Mathlib.Analysis.Real.Sqrt

/-! # Existence and uniqueness of the real table and the small root formula

Every nontrivial evaluation reads strictly shorter entries. Iterating the
update therefore stabilizes at each argument, including on unlisted codes.
-/
@[expose] public section
namespace Domino.Checker.Direct
noncomputable section

private theorem clip_length (p : Code) (k : ℕ) : (clip p k).length = p.length := by
  induction p generalizing k with
  | nil => rfl
  | cons i p ih => simp [clip,ih]

private theorem part_length (p : Code) (i j : ℕ) :
    (part p i j).length ≤ j-i := by
  simp [part,clip_length]

namespace Values

def Agree (u w : Values) (n : ℕ) := ∀ a b : Code, a.length + b.length < n →
  u.total a b = w.total a b ∧ u.last a b = w.last a b

variable {u w : Values} {g n : ℕ} {r : ℝ} {a b : Code}

private theorem step_eq (e : Agree u w n) (ha : a ≠ []) (hn : a.length+b.length ≤ n) :
    u.step g r a b = w.step g r a b := by
  have aux : (prev a).length + b.length < n := by
    have := List.length_pos_iff.mpr ha
    simp only [prev,List.length_take]
    omega
  unfold step
  dsimp only
  rw [(e _ _ aux).1]
  suffices ((List.range (a.length+1)).map fun i ↦
      ((List.range (b.length+1)).map (u.product a b i)).sum) =
      ((List.range (a.length+1)).map fun i ↦
      ((List.range (b.length+1)).map (w.product a b i)).sum) by rw [this]
  apply List.map_congr_left
  intro i hi
  apply congrArg List.sum
  apply List.map_congr_left
  intro v hv
  simp only [List.mem_range] at hi hv
  unfold product
  dsimp only
  split
  · rfl
  · rename_i hc
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hc
    have left : (a.take i).length + (part b v b.length).length < n := by
      rw [List.length_take]
      have := part_length b v b.length
      omega
    have right : (part a (max i (a.length-width a a.length)) a.length).length +
        (part b (v-width b v) v).length < n := by
      have := part_length a (max i (a.length-width a a.length)) a.length
      have := part_length b (v-width b v) v
      omega
    rw [(e _ _ left).2,(e _ _ right).1]

def nextTotal (w : Values) (g : ℕ) (r : ℝ) (a b : Code) :=
  if a = [] then r else w.total (prev a) b + w.step g r a b

def advance (w : Values) (g : ℕ) (r : ℝ) : Values where
  total a b := if a = [] then w.nextTotal g r b [] else w.nextTotal g r a b
  last a b := if a = [] then w.nextTotal g r b [] else w.step g r a b

private theorem improve (e : Agree u w n) : Agree (u.advance g r) (w.advance g r) (n+1) := by
  have eq (a b : Code) (hn : a.length + b.length ≤ n) :
      u.nextTotal g r a b = w.nextTotal g r a b := by
    unfold nextTotal
    split
    · rfl
    · rename_i ha
      have hp := List.length_pos_iff.mpr ha
      rw [step_eq e ha hn, (e (prev a) b (by simp only [prev,List.length_take]; omega)).1]
  intro a b hn
  simp only [advance]
  split
  · exact ⟨eq b [] (by simp; omega),eq b [] (by simp; omega)⟩
  · rename_i ha
    exact ⟨eq a b (by omega), step_eq e ha (by omega)⟩

def stage (g : ℕ) (r : ℝ) : ℕ → Values
  | 0 => ⟨fun _ _ ↦ 0, fun _ _ ↦ 0⟩
  | i+1 => (stage g r i).advance g r

private theorem stable (g : ℕ) (r : ℝ) (k i : ℕ) :
    Agree (stage g r k) (stage g r (k+i)) k := by
  induction k with
  | zero => exact fun _ _ h ↦ False.elim (Nat.not_lt_zero _ h)
  | succ k ih =>
    rw [Nat.succ_add,stage,stage]
    exact improve ih

def solution (g : ℕ) (r : ℝ) : Values where
  total a b := (stage g r (a.length+b.length+1)).total a b
  last a b := (stage g r (a.length+b.length+1)).last a b

private theorem fixed (g : ℕ) (r : ℝ) (a b : Code) :
    let w := solution g r
    w.total a b = (w.advance g r).total a b ∧ w.last a b = (w.advance g r).last a b := by
  have h : Agree (stage g r (a.length+b.length)) (solution g r) (a.length+b.length) := by
    intro x y hs
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hs
    rw [hi]
    have he := stable g r (x.length+y.length+1) i x y (by omega)
    exact ⟨he.1.symm,he.2.symm⟩
  exact improve h a b (by omega)

theorem solves (g : ℕ) (r : ℝ) : Recurrence (solution g r) g r := by
  constructor
  · exact (fixed g r [] []).1
  · intro b
    rw [(fixed g r [] b).1,(fixed g r b []).1]
    cases b <;> simp [advance]
  · intro b
    rw [(fixed g r [] b).1,(fixed g r [] b).2]
    rfl
  · intro a b ha
    rw [(fixed g r a b).2]
    simp [advance,ha]
  · intro a b ha
    rw [(fixed g r a b).1,(fixed g r a b).2]
    simp [advance,nextTotal,ha]

private theorem same (e : Recurrence w g r) (a b : Code) :
    w.total a b = (w.advance g r).total a b ∧ w.last a b = (w.advance g r).last a b := by
  have hh (p q : Code) (hp : p ≠ []) : w.total p q = w.nextTotal g r p q := by
    rw [e.accum p q hp,e.diff p q hp,nextTotal,ite_eq_right hp]
  by_cases ha : a = []
  · subst a
    simp only [advance,e.null,ite_true,e.flip]
    by_cases hb : b = []
    · subst b
      simp [nextTotal,e.init]
    · exact ⟨hh _ _ hb,hh _ _ hb⟩
  · simp only [advance,ite_eq_right ha]
    exact ⟨hh _ _ ha,e.diff _ _ ha⟩

theorem unique (e : Recurrence w g r) (f : Recurrence u g r) : w = u := by
  have all (k : ℕ) : Agree w u k := by
    induction k with
    | zero => exact fun _ _ h ↦ False.elim (Nat.not_lt_zero _ h)
    | succ k ih =>
      intro a b hn
      rw [(same e a b).1,(same e a b).2,(same f a b).1,(same f a b).2]
      exact improve ih a b hn
  have t : w.total = u.total := funext fun a ↦ funext fun b ↦
    (all _ a b (Nat.lt_succ_self _)).1
  have l : w.last = u.last := funext fun a ↦ funext fun b ↦
    (all _ a b (Nat.lt_succ_self _)).2
  cases w
  cases u
  congr

end Values

def small (g : ℕ) : ℝ := ((g:ℝ)-Real.sqrt ((g:ℝ)^2-4*g*unit))/2
/-- Above `4 * unit`, the smaller quadratic root is positive, below half the grid and solves the root equation. -/
theorem small_ok {g : ℕ} (hg : 4*unit < g) : SmallRoot g (small g) := by
  have hu := unit_pos
  have h : 4*(unit:ℝ) < g := by exact_mod_cast hg
  have hp : (0:ℝ) < g := by linarith
  have hd : 0 < (g:ℝ)^2-4*g*unit := by nlinarith
  have hs := Real.sq_sqrt hd.le
  unfold small
  constructor
  · nlinarith [mul_pos hp hu]
  · linarith [Real.sqrt_pos.mpr hd]
  · generalize Real.sqrt _ = d at hs ⊢
    field_simp
    linarith

end
end Domino.Checker.Direct
