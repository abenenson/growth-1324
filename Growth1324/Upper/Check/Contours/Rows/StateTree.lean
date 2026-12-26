import Growth1324.Upper.Check.Contours.Rows.SharedPrices

/-! The contour check (`ContourBinding.accept`) with constructed literals. The packet supplies a
tree of states only. The two feature lists, five scalars and the layout of each literal are computed
from the book and the state. The key test holds by construction for `withPrices B P`. -/
namespace Folded.Order
open Contour

inductive Skel where
  | nil
  | cons (s : State) (children siblings : Skel)

variable {B : Book} {p : State}

def fill (B : Book) : Skel → Forest
  | .nil => .nil
  | .cons s c t => .cons s (expected B s) (fill B c) (fill B t)

def strip : Forest → Skel
  | .nil => .nil
  | .cons s _ c t => .cons s (strip c) (strip t)

def skelOK (p : State) : Skel → Bool
  | .nil => true
  | .cons s c t => decide (advance s = p ∧ s ≠ ao) && skelOK s c && skelOK p t

def skelKeys : Skel → List State
  | .nil => []
  | .cons s c t => s :: (skelKeys c ++ skelKeys t)

def fillTree (B : Book) (f : Skel) : Tree := ⟨ao,expected B ao,fill B f⟩

theorem fill_valid (B : Book) (p : State) (f : Skel) : valid B p (fill B f) = skelOK p f := by
  induction f generalizing p with
  | nil => rfl
  | cons s c t hc ht => simp only [fill,valid,skelOK,hc,ht,eq_self,and_true]

theorem fill_keys (B : Book) (f : Skel) : keys (fill B f) = skelKeys f := by
  induction f with
  | nil => rfl
  | cons s c t hc ht => rw [fill,keys,skelKeys,hc,ht]

theorem fill_check (B : Book) (f : Skel) :
    check B (fillTree B f) = (skelOK ao f && inventory (ao :: skelKeys f)) := by
  simp only [check,fillTree,order,fill_valid,fill_keys,eq_self,and_self,decide_true,
    Bool.true_and]

theorem fill_strip (f : Forest) (h : valid B p f = true) : fill B (strip f) = f := by
  induction f generalizing p with
  | nil => rfl
  | cons s x c t hc ht =>
    simp only [valid,Bool.and_eq_true] at h
    obtain ⟨⟨h,vc⟩,vt⟩ := h
    have e := (of_decide_eq_true h).2.2
    rw [strip,fill,hc vc,ht vt,← e]

/-- Every accepted literal tree is the filled tree of its states. -/
theorem tree_filled {T : Tree} (h : check B T = true) : T = fillTree B (strip T.forest) := by
  obtain ⟨⟨hr,hh⟩,v,_⟩ := unpack h
  rcases T with ⟨root,head,forest⟩
  change root = ao at hr
  subst hr
  change head = expected B ao at hh
  subst hh
  have e := fill_strip forest v
  change _ = Tree.mk ao (expected B ao) (fill B (strip forest))
  rw [e]

end Folded.Order

namespace ContourBinding
open Contour Folded.Order RootBinding Packed

variable (B : Book) (P : Graph.Word → ℕ)

/-- Only the arithmetic of a contour row. -/
def slimRow (q₀ : ℕ) (s : State) (x p : Literal) : Bool :=
  decide (0 < x.g ∧ 0 < x.hs ∧ (s.val = [] ∨ closeOK x.q x.g x.gc = true) ∧
    branch q₀ x p = true)

theorem slim_eq (s : State) (x p : Literal) :
    rowOK (withPrices B P) s x p = slimRow (B.q (enter start)) s x p := by
  rw [Bool.eq_iff_iff,rowOK,slimRow,decide_eq_true_eq,decide_eq_true_eq]
  exact ⟨fun h => h.2,fun h => ⟨keys_constructed B P s,h⟩⟩

/-- Both prices are direct reads of `P`. No suffix word is decoded again. -/
def slimLit (s : State) : Literal :=
  { expected B s with hs := P (current s.val), ho := (oldest s.val).map P }

theorem slim_literal (s : State) : expected (withPrices B P) s = slimLit B P s := by
  have hs : extend P (suffix s.val) = P (current s.val) := on_stack P s
  have ho : (expected (withPrices B P) s).ho = (oldest s.val).map P := by
    rw [due_constructed,oldest_eq,Option.map_map]
    rfl
  unfold slimLit
  rw [← hs,← ho]
  rfl

/-- The contour check on a tree of states. -/
def slimAccept (f : Skel) : Bool :=
  decide ((skelOK ao f && inventory (ao :: skelKeys f)) = true ∧
    format (withPrices B P) (fillTree (withPrices B P) f) = true ∧ P [] = U ∧
    ∀ z ∈ passed (fillTree (withPrices B P) f),
      slimRow (B.q (enter start)) z.1 z.2.1 z.2.2 = true)
/-- For a book with graph prices, checking the filled tree gives the same Boolean as checking its state tree. -/
theorem slim_accept (f : Skel) :
    accept (withPrices B P) (fillTree (withPrices B P) f) = slimAccept B P f := by
  rw [Bool.eq_iff_iff,accept,slimAccept,decide_eq_true_eq,decide_eq_true_eq]
  simp only [fill_check,slim_eq]
  rfl

/-- Completeness for the original tree format. -/
theorem slim_complete {T : Tree} (h : accept (withPrices B P) T = true) :
    slimAccept B P (strip T.forest) = true := by
  have c : check (withPrices B P) T = true := by
    rw [accept,decide_eq_true_eq] at h
    exact h.1
  rw [← slim_accept,← tree_filled c]
  exact h

end ContourBinding
