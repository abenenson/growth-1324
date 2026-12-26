module

public import Growth1324.Lower.Law.Context.Concatenation
public import Growth1324.Lower.Finite.Blocks.StackBound
public import Growth1324.Lower.Finite.Blocks.PrescribedCuts

/-! # Columns of independent reflected pairs

Each unit contains two pieces of the same size pair. Exchange the two
forests in the second piece. On either side the exposed lists are
read in generation order, with the units reversed on the red side.
-/
@[expose] public section
namespace Domino.Motif.Column
open Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
open Context Forest Transfer
noncomputable section

variable {α : Type} {a b : ℕ} (f : α → Pair)

def unitPair (u : α × α) := follow (f u.1) (f u.2).swap

def stack : List (α × α) → Pair
  | [] => (.nil,.nil)
  | u::l => follow (unitPair f u) (stack l)

def side : List (α × α) → List Forest
  | [] => []
  | u::l => (f u.1).1.mirror :: (f u.2).2.mirror :: side l

def flipSide (l : List (α × α)) := l.reverse.map Prod.swap

def count (u : α × α) := shuffles (f u.1) * shuffles (f u.2)

def widthAt (a b : ℕ) (l : List (α × α)) := l.length * (a + b)

def Sized (a b : ℕ) := ∀ i, nodes (f i).1 = a ∧ nodes (f i).2 = b

theorem shuffle_swap (p : Pair) : shuffles p.swap = shuffles p := by
  simp only [shuffles,Prod.fst_swap,Prod.snd_swap]
  rw [Domino.mirror_count (cell p.2 rfl),Domino.mirror_twice]

theorem stack_le (l : List (α × α)) :
    (l.map (count f)).prod ≤ shuffles (stack f l) := by
  induction l with
  | nil =>
    have e : cell .nil rfl = Transfer.blank := Subtype.ext (Equiv.ext fun i ↦ Fin.elim0 i)
    rw [List.map_nil,List.prod_nil,stack,shuffles]
    change (1 : ℝ) ≤ multiplicity (cell .nil rfl) (Domino.mirror (cell .nil rfl))
    rw [e]
    exact blank_edge _
  | cons u l ih =>
    have h := shuffles_follow (f u.1) (f u.2).swap
    rw [shuffle_swap] at h
    rw [List.map_cons,List.prod_cons,stack]
    refine le_trans ?_ (shuffles_follow _ _)
    exact (mul_le_mul_of_nonneg_left ih (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).trans
      (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))

theorem upper (l : List (α × α)) : combine (side f l) = (stack f l).1.mirror := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    simp only [side,combine,ih,stack,unitPair,Context.follow,Prod.fst_swap,mirror_join,join_assoc]

theorem side_join (l k : List (α × α)) :
    combine (side f (l ++ k)) = (combine (side f k)).join (combine (side f l)) := by
  induction l with
  | nil => simp [side,combine]
  | cons u l ih => simp only [List.cons_append,side,combine,ih,join_assoc]

theorem lower (l : List (α × α)) :
    combine (side f (flipSide l)) = (stack f l).2.mirror := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    rw [show flipSide (u::l) = flipSide l ++ [u.swap] by simp [flipSide],side_join,ih]
    simp only [side,combine,stack,unitPair,Context.follow,Prod.snd_swap,Prod.fst_swap,
      mirror_join,join_assoc,join]

theorem unit_sizes (h : Sized f a b) (u : α × α) :
    nodes (unitPair f u).1 = a+b ∧ nodes (unitPair f u).2 = a+b := by
  simp [unitPair,Context.follow,nodes_join,(h u.1).1,(h u.1).2,(h u.2).1,(h u.2).2]

theorem lengths (h : Sized f a b) (l : List (α × α)) :
    nodes (stack f l).1 = widthAt a b l ∧ nodes (stack f l).2 = widthAt a b l := by
  induction l with
  | nil => simp [stack,widthAt,nodes]
  | cons u l ih =>
    simp only [stack,Context.follow,nodes_join,(unit_sizes f h u).1,(unit_sizes f h u).2,
      ih.1,ih.2,widthAt,List.length_cons,Nat.succ_mul]
    exact ⟨Nat.add_comm _ _,trivial⟩

theorem unit_inj (h : Sized f a b) (hf : Function.Injective f) :
    Function.Injective (unitPair f) := by
  intro u v e
  obtain ⟨x,y⟩ := join_recover ((h u.1).1.trans (h v.1).1.symm) (congrArg Prod.fst e :
    (f u.1).1.join (f u.2).2 = (f v.1).1.join (f v.2).2)
  obtain ⟨z,w⟩ := join_recover ((h u.2).1.trans (h v.2).1.symm) (congrArg Prod.snd e :
    (f u.2).1.join (f u.1).2 = (f v.2).1.join (f v.1).2)
  exact Prod.ext (hf (Prod.ext x w)) (hf (Prod.ext z y))

theorem stack_inj (h : Sized f a b) (hf : Function.Injective f)
    {l k : List (α × α)} (len : l.length = k.length) (e : stack f l = stack f k) : l = k := by
  induction l generalizing k with
  | nil => cases k <;> simp_all only [List.length_cons,List.length_nil,Nat.zero_ne_add_one]
  | cons u l ih =>
    cases k with
    | nil => simp at len
    | cons v k =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      have t : widthAt a b l = widthAt a b k := by rw [widthAt,widthAt,len]
      have eq₁ := ((unit_sizes f h u).1.trans (unit_sizes f h v).1.symm)
      have eq₂ := (lengths f h l).2.trans (t.trans (lengths f h k).2.symm)
      simp only [stack,Context.follow,Prod.mk.injEq] at e
      obtain ⟨x,y⟩ := join_recover eq₁ e.1
      obtain ⟨z,w⟩ := join_recover eq₂ e.2
      rw [unit_inj f h hf (Prod.ext x w),ih len (Prod.ext y z)]

end
end Domino.Motif.Column
