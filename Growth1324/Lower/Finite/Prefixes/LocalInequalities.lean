module

public import Growth1324.Lower.Finite.Prefixes.IntervalCosts

/-! # From a label pass to an actual prefix of the forest

Use common coordinates starting at the first vertex of the retained label.
An internal pass may skip a further prefix. No division requires the
rate at the first vertex, even when that vertex is not the global first.
-/
@[expose] public section
namespace Domino.Motif
open Finset Forest Predictor Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
open scoped Classical
noncomputable section

variable {κ : Type} [Fintype κ] {m : Menu} {B : Prices κ}
variable {g : ℕ} {r : ℝ} {t : Frozen m} {c : Chain t}
variable {A : Assignment m B} {w : κ → ℝ}

structure LocalPass (A : Assignment m B) (w : κ → ℝ) (g : ℕ) (r : ℝ) (c : Chain t)
    (U H : ℕ → ℝ) (p : Forest) (u : ℕ) where
  step : ℕ → ℝ
  inc : ℕ → ℝ
  V : ℕ → ℝ
  zero : V 0 = 0
  nn : ∀ k < u, 0 ≤ V k
  test : ∀ k < u,
    let v := if u-k ≤ nodes p then Ledger.amounts A w g r c p (u-k) else (0,0)
    (0 ≤ step k ∧ step k ≤ v.1) ∧ (0 ≤ inc k ∧ inc k ≤ v.2)
  pass : ∀ k < u, V (k+1) ≤ V k / U k + inc k + step k * H k

def pad (o : ℕ) (H : ℕ → ℝ) (i : ℕ) := if i < o then 0 else H (i-o)

namespace LocalPass
variable {U H : ℕ → ℝ} {p G f : Forest} {o u n : ℕ}
variable (P : LocalPass A w g r c U H p u) (L : Ledger A w g r c) (hr : SmallRoot g r)
    (atEnd : o+u = n+1) (bound : n < nodes f)
    (gap : (Context.gaps f ++ [f])[n+1]? = some G) (prom : Promotes G p)
    (floor : ∀ k < u, 0 ≤ H k)
    (cap : ∀ k < u, 0 < k → t.rateAt f (o+k) ≤ U k)

include L atEnd bound gap prom in
theorem bounds {i : ℕ} (hi : i ≤ n) :
    let D := A.process w hr t f
    (0 ≤ pad o P.step i ∧ pad o P.step i ≤ D.Q i (n+1)) ∧
    (0 ≤ pad o P.inc i ∧ pad o P.inc i ≤ D.combined i (n+1)) := by
  intro D
  have zero : 0 ≤ D.Q i (n+1) ∧ 0 ≤ D.combined i (n+1) :=
    ⟨Frozen.ordinary_nonneg hr _ _ _,L.nonnegative hr hi bound⟩
  by_cases h : i < o
  · simp only [pad,ite_eq_left h]
    exact ⟨⟨le_rfl,zero.1⟩,le_rfl,zero.2⟩
  have v := P.test (i-o) (by omega)
  dsimp only at v
  rw [show u-(i-o) = n+1-i by omega] at v
  simp only [pad,ite_eq_right h]
  split at v
  · rename_i l
    have a := L.available hr gap prom hi bound l
    exact ⟨⟨v.1.1,v.1.2.trans a.1⟩,v.2.1,v.2.2.trans a.2⟩
  exact ⟨⟨v.1.1,v.1.2.trans zero.1⟩,v.2.1,v.2.2.trans zero.2⟩

include L atEnd bound gap prom floor cap in
theorem lift (hu : 0 < u) :
    ∃ pass : (A.process w hr t f).Pass n, pass.lower = pad o H ∧ pass.V (n+1) = P.V u := by
  refine ⟨{ upper := fun i ↦ U (i-o)
            lower := pad o H
            step := pad o P.step
            inc := pad o P.inc
            V := fun i ↦ P.V (i-o)
            start := by simp [P.zero]
            nn := fun i hi ↦ P.nn _ (by omega)
            rate := ?_
            residual := ?_
            ordinary := fun i hi ↦ (P.bounds L hr atEnd bound gap prom hi).1
            charge := fun i hi ↦ (P.bounds L hr atEnd bound gap prom hi).2
            pass := ?_ },rfl,?_⟩
  · intro i hi
    by_cases h : i ≤ o
    · exact Or.inl (by rw [Nat.sub_eq_zero_of_le h,P.zero])
    right
    have e := cap (i-o) (by omega) (by omega)
    rwa [Nat.add_sub_of_le (by omega : o ≤ i)] at e
  · intro i hi
    unfold pad
    split
    · exact le_rfl
    · exact floor _ (by omega)
  · intro i hi
    by_cases h : i < o
    · simp only [pad,ite_eq_left h,Nat.sub_eq_zero_of_le h.le,Nat.sub_eq_zero_of_le h,
        P.zero,zero_div,zero_mul,zero_add,le_refl]
    simp only [pad,ite_eq_right h,show i+1-o = i-o+1 by omega]
    exact P.pass _ (by omega)
  · exact congrArg P.V (show n+1-o = u by omega)

end LocalPass
end
end Domino.Motif
