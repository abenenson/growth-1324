module

public import Growth1324.Lower.Finite.Prefixes.LabelHistory

/-! # A finite plan for every nonempty retained label and mode

A single array H is shared by all the internal passes in a plan. Only
earlier entries may enter a refresh. The final payment checks the
actual rate and slack in the indicated mode.
-/
@[expose] public section
namespace Domino.Motif
open Finset Forest Predictor Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
open scoped Classical
noncomputable section

variable {κ : Type} [Fintype κ] {m : Menu} {B : Prices κ}
variable {g : ℕ} {r : ℝ} {t : Frozen m} {c : Chain t}
variable {A : Assignment m B} {w : κ → ℝ}
open Frozen

def ceilings (t : Frozen m) (mode : Bool) (p : Forest) (k : ℕ) :=
  (Hint.read mode p k).cap t

def guarantee (c : Chain t) (mode : Bool) (p : Forest) (k : ℕ) :=
  (Hint.read mode p k).stored c

structure LabelPlan (A : Assignment m B) (w : κ → ℝ) (g : ℕ) (r : ℝ) (c : Chain t)
    (mode : Bool) (p : Forest) where
  H : ℕ → ℝ
  nn : ∀ k < nodes p, 0 ≤ H k
  start : H 0 ≤ guarantee c mode p 0
  earlier : ∀ k, k+1 < nodes p → ∀ x : Context.Entry, (Context.trace p)[k+1]? = some x →
    let U := ceilings t mode p
    let a := guarantee c mode p (k+1)
    if x.2 = .nil then
      H (k+1) ≤ max a ((c.a+c.b*H k)/U (k+1)-1)
    else
      ∃ P : LocalPass A w g r c U H x.2 (k+1),
        H (k+1) ≤ max a (P.V (k+1)/U (k+1)-1)
  finish : ∃ P : LocalPass A w g r c (ceilings t mode p) H p (nodes p),
    (1+t.slack mode p 0)*t.rate mode p 0 ≤ P.V (nodes p)

def Plans (A : Assignment m B) (w : κ → ℝ) (g : ℕ) (r : ℝ) (c : Chain t) : Prop :=
  ∀ mode, ∀ p ∈ m.labels, p ≠ .nil → Nonempty (LabelPlan A w g r c mode p)

namespace LabelPlan
variable {f G : Forest} {o n : ℕ} (L : Ledger A w g r c) (hr : SmallRoot g r)
    (gap : (Context.gaps f ++ [f])[n+1]? = some G)
    (offset : o + nodes (m.label G) = n+1)
    (plan : LabelPlan A w g r c (m.hidden G) (m.label G))

include gap offset in
theorem upper {k : ℕ} (hk : k < nodes (m.label G)) (pos : 0 < k) :
    t.rateAt f (o+k) ≤ ceilings t (m.hidden G) (m.label G) k :=
  (Hint.valid m gap offset hk).upper t (Hint.later _ _ pos)

include L gap offset in
theorem internal (bound : n < nodes f) (k : ℕ) (hk : k < nodes (m.label G)) :
    c.Estimate (A.process w hr t f) (stateAt f) (pad o plan.H) (o+k) := by
  have base : guarantee c (m.hidden G) (m.label G) k ≤ c.floor (stateAt f (o+k)) :=
    (Hint.valid m gap offset hk).floor c
  have val (i : ℕ) : pad o plan.H (o+i) = plan.H i := by simp [pad]
  cases k with
  | zero =>
    apply Chain.Estimate.stored
    rw [val]
    exact plan.start.trans base
  | succ k =>
    have up := upper (t := t) gap offset hk (by omega)
    obtain ⟨x,q,hx,hq,hp,eq⟩ := Hint.entry m gap offset hk
    have check := plan.earlier k hk x hx
    dsimp only at check
    rw [← Nat.add_assoc] at hq up base ⊢
    have a : o+k < nodes f := by omega
    have now : pad o plan.H (o+k+1) = plan.H (k+1) := val (k+1)
    split at check
    · rename_i empty
      have ne := (eq (.inr (Hint.exact_empty hx empty))).1.trans empty
      rw [ne] at hq
      obtain ⟨skip,ha,hb⟩ := L.empty hr a hq
      refine .empty _ up ?_ skip ha hb ?_
      · rw [val]; exact plan.nn _ (by omega)
      · rw [now,val]
        exact check.trans (max_le_max base le_rfl)
    obtain ⟨P,h⟩ := check
    obtain ⟨p,lo,v⟩ := P.lift L hr (show o+(k+1) = o+k+1 by omega) a hq
      ((m.label_spec q).2.1.trans hp) (fun i hi ↦ plan.nn _ (by omega))
      (fun i hi pos ↦ upper gap offset (by omega) pos) (by omega)
    refine .refresh p _ up (fun i _ ↦ (congrFun lo i).le) ?_
    rw [now,v]
    exact h.trans (max_le_max base le_rfl)

include L plan gap offset in
theorem terminal (bound : n < nodes f) (ne : G ≠ .nil) :
    c.Terminal (A.process w hr t f) (stateAt f) n := by
  have pos : 0 < nodes (m.label G) := by
    have h := m.label_ne ne
    cases he : m.label G with
    | nil => exact False.elim (h he)
    | node => simp [nodes]
  obtain ⟨P,paid⟩ := plan.finish
  obtain ⟨p,lo,v⟩ := P.lift L hr offset bound gap (m.label_spec G).2.1 plan.nn
    (fun _ hk h ↦ upper gap offset hk h) pos
  refine .replay (pad o plan.H) ⟨?_,p,fun i _ ↦ (congrFun lo i).le,?_⟩
  · intro i hi
    by_cases e : i < o
    · apply Chain.Estimate.stored
      rw [pad,ite_eq_left e]
      exact c.nn _
    have h := internal L hr gap offset plan bound (i-o) (by omega)
    rwa [Nat.add_sub_of_le (le_of_not_gt e)] at h
  · change (1+c.floor (stateAt f (n+1))) * t.rateAt f (n+1) ≤ _
    rw [v,rateAt,Hint.state gap,Record.next,ite_eq_right ne]
    simpa [Chain.floor,ne,certified,actual] using paid

include L in
/-- Each gap after a vertex, including the last one for a nonempty forest. -/
theorem all (plans : Plans A w g r c) (f : Forest) (n : ℕ) (bound : n < nodes f) :
    c.Terminal (A.process w hr t f) (stateAt f) n := by
  have hn : n < (visits f).length := by rwa [visits_length]
  have e := visited f hn
  let p := (visits f)[n]
  by_cases h : p = .nil
  · change (visits f)[n] = .nil at h
    rw [h] at e
    obtain ⟨skip,ha,hb⟩ := L.empty hr bound e
    have step : stateAt f (n+1) = (stateAt f n).advance := by
      rw [Hint.state e,Record.next,ite_eq_left rfl]
    refine .run step ?_ skip ha hb
    change t.rateAt f (n+1) = _
    rw [rateAt,step]; rfl
  obtain ⟨plan⟩ := plans (m.hidden p) _ (m.label_spec p).1 (m.label_ne h)
  have le : nodes p ≤ n+1 := by have a := Context.gap_barrier e; unfold p; omega
  exact terminal L hr e (Nat.sub_add_cancel ((m.label_spec p).2.1.le.trans le)) plan bound h

end LabelPlan
end
end Domino.Motif
