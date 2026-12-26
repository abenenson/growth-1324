import Growth1324.Upper.Check.Contours.Rows.OldestFrame
import Growth1324.Upper.Rounding.Order.PackingGuards

/-! The arithmetic comparisons in the contour rows use natural numbers. -/
namespace ContourBinding
open Contour Folded.Order RootBinding Packed

def branch (q₀ : ℕ) (x p : Literal) : Bool :=
  match x.ho with
  | none => plainOK x.q x.g x.hs p.g p.hs
  | some h => decide (0 < h) && lapseOK q₀ x.q x.g x.hs p.g p.hs h

def rowOK (B : Book) (s : State) (x p : Literal) : Bool :=
  decide (keysOK B s = true ∧ 0 < x.g ∧ 0 < x.hs ∧
    (s.val = [] ∨ closeOK x.q x.g x.gc = true) ∧
    branch (B.q (enter start)) x p = true)

def accept (B : Book) (T : Tree) : Bool :=
  decide (check B T = true ∧ format B T = true ∧ B.H [] = U ∧
    ∀ z ∈ passed T, rowOK B z.1 z.2.1 z.2.2 = true)

def H (B : Book) (w : Graph.Word) : ℚ := (B.H w : ℚ) / U

def q (B : Book) (i : State) : ℚ := (B.q i : ℚ) / Q

/-- The gauge is homogeneous. Normalize by the empty stack, with zero off the tree. -/
def g (B : Book) (T : Tree) (s : Stack) : ℚ :=
  (((order T).find? (fun i => decide (i.val = s))).map B.g |>.getD 0 : ℕ) /
    (B.g (enter start) : ℚ)

variable {B : Book} {T : Tree} (ok : accept B T = true)
include ok

theorem accepted :
    check B T = true ∧ format B T = true ∧ B.H [] = U ∧
    ∀ z ∈ passed T, rowOK B z.1 z.2.1 z.2.2 = true := by
  exact of_decide_eq_true ok

theorem checked (i : State) :
    rowOK B i (expected B i) (expected B (advance i)) = true := by
  exact (accepted ok).2.2.2 (i,expected B i,expected B (advance i))
    ((passed_iff (accepted ok).1 i _ _).mpr ⟨rfl,rfl⟩)

theorem fields (i : State) :
    keysOK B i = true ∧ 0 < B.g i ∧ 0 < B.H (suffix i.val) ∧
    (i.val = [] ∨ closeOK (B.q i) (B.g i) (B.g (enter (finish i))) = true) ∧
    branch (B.q (enter start)) (expected B i) (expected B (advance i)) = true := by
  have t := checked ok i
  rw [rowOK,decide_eq_true_eq] at t
  exact t

theorem strict (i : State) : B.q i < Q := by
  have f := (accepted ok).2.1
  rw [format,decide_eq_true_eq] at f
  have h := (f i (cover (accepted ok).1 i)).1
  omega

def bias : Scan.Bias where
  q := q B
  lo i := by unfold q; positivity
  hi i := by
    rw [q,div_lt_iff₀ (by norm_num [Q]),one_mul]
    exact_mod_cast strict ok i

theorem bias_eq (i : State) : (bias ok).q i = (B.q i : ℚ) / 2^30 := by
  change (B.q i : ℚ) / (Q : ℚ) = _
  norm_num [Q]

theorem aligned : alignedBook B T (bias ok) = true := by
  rw [alignedBook,decide_eq_true_eq]
  exact ⟨(accepted ok).1,(accepted ok).2.1,fun i _ => bias_eq ok i⟩

theorem gauge (i : State) : g B T i.val = (B.g i : ℚ) / B.g (enter start) := by
  unfold g
  cases e : (order T).find? (fun j => decide (j.val = i.val)) with
  | none =>
    have h := List.find?_eq_none.mp e i (cover (accepted ok).1 i)
    exact False.elim (h (by simp))
  | some j =>
    have t := List.find?_some e
    have h : j = i := Subtype.ext (of_decide_eq_true t)
    subst j
    rfl

theorem value (i : State) :
    Charge.val (H B) i.val = (B.H (suffix i.val) : ℚ) / U := by
  rw [((keys_iff B i).mp (fields ok i).1).2]
  rfl

theorem expired (i : State) :
    (expected B i).ho = (Charge.expire i.val).map (fun w => B.H (bits w)) := by
  change (B.expiry i).map B.H = _
  rw [((keys_iff B i).mp (fields ok i).1).1, Option.map_map]
  rfl

end ContourBinding
