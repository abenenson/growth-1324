module

public import Growth1324.Forest.ReflectedEdge
public import Growth1324.Forest.Strip

@[expose] public section

/-!
# Finite continuations with a prescribed first word

The alphabet consists of literal pairs of a next word and a shuffle.
The projection of a path records both, including the first shuffle.
There is no constraint on the first letter of any shuffle.
-/

noncomputable section
namespace Growth1324.Forest.EdgeBound
open Trace ReflectedEdge Plot
open scoped Classical

variable {t j : ℕ} {u v w : Bits}

theorem no_crossing (h : ¬ Bundle.Crossing ⟨u,v,w⟩) : ¬ Crossing u w v := by
  rintro ⟨a,b,c,d,i,k,l,m,ab,bc,cd,ha,hb,hc,hd,
    ⟨p,q,r,s,ny,ps,pq⟩,⟨x,y,z,f,nx,px,pz⟩⟩
  exact h ⟨b,c,x,q,bc,⟨k,hb,px⟩,⟨l,hc,pq⟩,
    ⟨d,z,y,f,cd,⟨m,hd,pz⟩,nx⟩,⟨a,s,p,r,ab,⟨i,ha,ps⟩,ny⟩⟩

/-- A chain with j joins has j+1 cells. Each has t vertices. -/
def widths (t : ℕ) : ℕ → List ℕ
  | 0 => [t]
  | j+1 => t :: widths t j

theorem widths_sum (t j : ℕ) : (widths t j).sum = (j+1)*t := by
  induction j with
  | zero => simp [widths]
  | succ j ih => rw [widths, List.sum_cons, ih, Nat.add_mul (j+1) 1, one_mul, add_comm]

theorem widths_first (t j : ℕ) : first (widths t j) = t := by
  cases j <;> rfl

theorem widths_pos (t j : ℕ) : 0 < (widths t j).length := by
  cases j <;> simp [widths]

theorem single_cell (hu : Cell t u) : Complete [t] (fun _ => u) := by
  rw [Complete]
  refine ⟨hu, by simp [seam], by simp [seam, first, List.count_replicate], ?_, trivial⟩
  rintro ⟨a,b,c,d,i,k,l,m,_,_,_,ha,_⟩
  have lt := occBound ha
  simp [seam, List.count_replicate] at lt

theorem prepend {s : Projection (widths t j)} (h : LegalPair t ⟨u,v,w⟩)
    (hs : Complete (widths t j) s) (hv : readEdge s 0 = v) :
    Complete (widths t (j+1)) (push u w s) := by
  have a : w.count true = t := h.1.1.1.symm.trans h.2.2.1
  have b : w.count false = first (widths t j) := by
    rw [widths_first]
    exact h.1.1.2.symm.trans (h.1.2.2.1.symm.trans h.2.2.2)
  change Complete (t :: widths t j) (push u w s)
  rw [Complete, push_zero, push_seam a b, push_rest, hv]
  exact ⟨⟨h.1.2.1, h.2.2.1⟩, a, b, no_crossing h.2.1, hs⟩

variable (t) (A : Finset (Bits × Bits))

def legal (u : Bits) (o : ↥A) := LegalPair t ⟨u, o.val.1, o.val.2⟩

/-- The index set for the first join retains the entire literal column. -/
abbrev Next (u : Bits) := {o : ↥A // legal t A u o}

def Z : ℕ → Bits → ℕ
  | 0, _ => 1
  | j+1, u => ∑ o : Next t A u, Z j o.val.val.1

theorem Z_succ (j : ℕ) (u : Bits) :
    Z t A (j+1) u = ∑ o : ↥A, if legal t A u o then Z t A j o.val.1 else 0 := by
  rw [Z, ← Finset.sum_filter]
  exact (Finset.sum_subtype _ (fun _ => by simp) (fun o : ↥A => Z t A j o.val.1)
    (p := legal t A u)).symm

/-- Recover the column from the first shuffle and the head of the tail.
After that, equality of tails recovers the remaining path index. -/
theorem encode (j : ℕ) (hu : Cell t u) :
    ∃ f : Fin (Z t A j u) → Projection (widths t j), Function.Injective f ∧
      ∀ i, Complete (widths t j) (f i) ∧ readEdge (f i) 0 = u := by
  induction j generalizing u with
  | zero =>
    rw [Z, widths]
    exact ⟨fun _ _ => u, fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨single_cell hu, rfl⟩⟩
  | succ j ih =>
    let N := Next t A u
    have cells (o : N) : Cell t o.val.val.1 := ⟨o.property.1.2.2, o.property.2.2.2⟩
    choose f inj spec using fun o : N => ih (cells o)
    let P := Σ o : N, Fin (Z t A j o.val.val.1)
    let g : P → Projection (widths t (j+1)) :=
      fun x => push u x.1.val.val.2 (f x.1 x.2)
    have ig : Function.Injective g := by
      rintro ⟨o,i⟩ ⟨p,k⟩ e
      change push u o.val.val.2 (f o i) = push u p.val.val.2 (f p k) at e
      have tail := congrArg rest e
      rw [push_rest, push_rest] at tail
      have sw := congrArg (fun s => readEdge s 1) e
      rw [push_one _ _ _ (widths_pos t j), push_one _ _ _ (widths_pos t j)] at sw
      have word := congrArg (fun s => readEdge s 0) tail
      rw [(spec o i).2, (spec p k).2] at word
      have eq : o = p := Subtype.ext (Subtype.ext (Prod.ext word sw))
      subst p
      exact congrArg (Sigma.mk o) (inj o tail)
    have card : Fintype.card P = Z t A (j+1) u := by
      simp only [P, N, Fintype.card_sigma, Fintype.card_fin, Z]
    let e := (Fintype.equivFinOfCardEq card).symm
    refine ⟨g ∘ e, ig.comp e.injective, fun i => ?_⟩
    have hs := spec (e i).1 (e i).2
    exact ⟨prepend (e i).1.property hs.1 hs.2, push_zero _ _ _⟩

theorem Z_le (j : ℕ) (hu : Cell t u) :
    (Z t A j u : ℝ) ≤ Strip.L ^ ((j+1)*t) := by
  obtain ⟨f, inj, spec⟩ := encode t A j hu
  let _ := fixed_finite (widths t j)
  let g : Fin (Z t A j u) → Fixed (widths t j) := fun i => ⟨f i, (spec i).1⟩
  have ig : Function.Injective g := fun _ _ e => inj (congrArg Subtype.val e)
  have h := (Nat.card_le_card_of_injective g ig).trans (fixed_card_le (widths_sum t j))
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h
  exact (Nat.cast_le.mpr h).trans (Strip.a_le_pow _)

end Growth1324.Forest.EdgeBound
