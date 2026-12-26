module

public import Growth1324.Lower.JoiningCell.Integers.Recurrence
public import Growth1324.Lower.JoiningCell.Integers.ExponentialBound

/-! # Real enclosures for the directed difference recurrence

We work in units of the last decimal place. The recurrence sums products before dividing
by a denominator in the same units before it is added to a prefix.
-/
@[expose] public section
namespace Domino.Checker.Direct
noncomputable section

def Box.Holds (b : Box) (x : ℝ) := b.lo ≤ x ∧ x ≤ b.hi

namespace Box.Holds
variable {a b : Box} {x y : ℝ}

theorem nn (ha : a.Holds x) : 0 ≤ x := (Nat.cast_nonneg _).trans ha.1

theorem add (ha : a.Holds x) (hb : b.Holds y) : (a.add b).Holds (x+y) := by
  simp only [Holds,Box.add,Nat.cast_add]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

theorem mul (ha : a.Holds x) (hb : b.Holds y) : (a.mul b).Holds (x*y) := by
  simp only [Holds,Box.mul,Nat.cast_mul]
  exact ⟨mul_le_mul ha.1 hb.1 (Nat.cast_nonneg _) ha.nn,
    mul_le_mul ha.2 hb.2 hb.nn (Nat.cast_nonneg _)⟩

theorem quot (ha : a.Holds x) (hb : b.Holds y) (h : 0 < b.lo) :
    (a.quot b).Holds (x/y) := by
  have hp : (0:ℝ) < b.lo := by positivity
  have hy := hp.trans_le hb.1
  constructor
  · exact Nat.cast_div_le.trans (div_le_div₀ ha.nn ha.1 hy hb.2)
  · refine (div_le_div₀ (Nat.cast_nonneg _) ha.2 hp hb.1).trans ?_
    apply (div_le_iff₀ hp).mpr
    have t : a.hi+b.lo-1 < (ceilDiv a.hi b.lo + 1)*b.lo :=
      (Nat.div_lt_iff_lt_mul h).mp (Nat.lt_succ_self _)
    rw [Nat.add_mul,one_mul] at t
    change _ ≤ (ceilDiv a.hi b.lo : ℝ) * _
    exact_mod_cast (show a.hi ≤ ceilDiv a.hi b.lo * b.lo by omega)

end Box.Holds

structure SmallRoot (g : ℕ) (r : ℝ) : Prop where
  pos : 0 < r
  small : r+r < g
  eqn : r = unit + r*r/g

theorem SmallRoot.lower {g : ℕ} {r : ℝ} (e : SmallRoot g r) (k : ℕ) :
    (iter g k : ℝ) ≤ r := by
  induction k with
  | zero =>
    rw [iter]
    exact (le_add_of_nonneg_right (div_nonneg (mul_nonneg e.pos.le e.pos.le)
      (Nat.cast_nonneg g))).trans_eq e.eqn.symm
  | succ k ih =>
    rw [iter,Nat.cast_add]
    refine le_trans (add_le_add_right (Nat.cast_div_le.trans ?_) _) e.eqn.ge
    rw [Nat.cast_mul]
    exact div_le_div_of_nonneg_right (mul_self_le_mul_self (Nat.cast_nonneg _) ih)
      (Nat.cast_nonneg _)

theorem SmallRoot.upper {g u : ℕ} {r : ℝ} (e : SmallRoot g r)
    (hu : unit ≤ u) (hs : u+u < g) (hm : u*u ≤ g*(u-unit)) : r ≤ u := by
  have h : (u:ℝ)*u ≤ g*((u:ℝ)-unit) := by
    rw [← Nat.cast_sub hu]
    exact_mod_cast hm
  have h' : (u:ℝ)+u < g := by exact_mod_cast hs
  have h0 : (0:ℝ) < g := by linarith [e.pos,e.small]
  have hh := (eq_div_iff h0.ne').mp (sub_eq_iff_eq_add'.mpr e.eqn)
  by_contra! bad
  nlinarith only [hh,h,mul_pos (sub_pos.mpr bad)
    (show (0:ℝ) < g-r-u by linarith [e.small])]

structure Params.Valid (h : Params) (r : ℝ) : Prop where
  holds : h.root.Holds r
  small : h.root.hi+h.root.hi < h.g
/-- If `params` succeeds, its interval contains any small root for the returned grid and its upper endpoint is below half the grid. -/
theorem params_valid {goal : ℕ} {h : Params} {r : ℝ}
    (ok : params goal = some h) (e : SmallRoot h.g r) : h.Valid r := by
  unfold params at ok
  dsimp only at ok
  split at ok
  · rename_i hx
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hx
    cases ok
    refine ⟨⟨e.lower 48,e.upper ?_ hx.2 hx.1.2⟩,hx.2⟩
    exact le_trans (hx.1.1.symm ▸ Nat.le_add_right _ _ : unit ≤ iter _ 48)
      (Nat.le_add_right _ _)
  · contradiction

def divisor (g : ℕ) (r : ℝ) (full : Bool) := (g:ℝ) - if full then r+r else r

theorem Params.Valid.den {h : Params} {r : ℝ} (e : h.Valid r) (full : Bool) :
    (h.den full).Holds (divisor h.g r full) ∧ 0 < (h.den full).lo := by
  have aux (b : Box) (x : ℝ) (hb : b.Holds x) (hs : b.hi < h.g) :
      Box.Holds ⟨h.g-b.hi,h.g-b.lo⟩ (h.g-x) ∧ 0 < h.g-b.hi := by
    have hu : b.lo ≤ b.hi := by exact_mod_cast hb.1.trans hb.2
    simp only [Box.Holds,Nat.cast_sub hs.le,Nat.cast_sub (hu.trans hs.le)]
    exact ⟨⟨sub_le_sub_left hb.2 _,sub_le_sub_left hb.1 _⟩,Nat.sub_pos_of_lt hs⟩
  cases full
  · exact aux _ _ e.holds ((Nat.le_add_right _ _).trans_lt e.small)
  · exact aux _ _ (e.holds.add e.holds) e.small

end
end Domino.Checker.Direct
