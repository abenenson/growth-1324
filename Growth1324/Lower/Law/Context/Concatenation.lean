module

public import Growth1324.Lower.Law.Context.OpenAncestors

/-! # Recovering two shuffles from a concatenation

In postorder the red indices form two consecutive intervals. The
placements on the second interval are translated by the first blue
size. A red inversion lies entirely within one piece, even when red
vertices from both pieces use the same gap at the boundary.
-/
@[expose] public section
namespace Domino.Motif.Context
open Checker Checker.Direct Checker.Direct.Cuts Forest
noncomputable section

variable {a b c d : Forest} {i : ℕ}

abbrev Layout (a c : Forest) :=
  {u : Placement (nodes a) (nodes c) // Profile.Valid (cell a rfl) (cell c rfl) u}

def place (x : Placement (nodes a) (nodes c)) (y : Placement (nodes b) (nodes d))
    (j : Fin (nodes (c.join d))) : ℕ :=
  if h : j.val < nodes c then (x.val ⟨j.val,h⟩).val
  else nodes a + (y.val ⟨j.val - nodes c, by
    have := j.isLt.trans_eq (nodes_join c d)
    omega⟩).val

theorem join_recover {a' b' : Forest} (h : nodes a = nodes a')
    (e : a.join b = a'.join b') : a = a' ∧ b = b' := by
  have eq := congrArg nodes e
  rw [nodes_join,nodes_join,h] at eq
  constructor
  · refine shape h fun i hi ↦ ?_
    rw [← rank_join_left hi b,e,rank_join_left (hi.trans_eq h)]
  · refine shape (Nat.add_left_cancel eq) fun i _ ↦ ?_
    apply Nat.add_left_cancel (n := nodes a)
    rw [← rank_join_right,e,h,rank_join_right]

theorem early (a b : Forest) (i : ℕ) (h : i ≤ nodes a) :
    barrier (a.join b) i ≤ barrier a i := by
  refine barrier_le.mpr ?_
  intro x y xy _ lo hi
  by_cases t : y < nodes a
  · rw [rank_join_left t] at lo ⊢
    rw [rank_join_left (xy.trans t)] at hi
    exact active xy t lo hi
  rw [show y = nodes a + (y-nodes a) by omega,rank_join_right] at lo
  omega

theorem late (a b : Forest) (i : ℕ) :
    barrier (a.join b) (nodes a + i) ≤ nodes a + barrier b i := by
  refine barrier_le.mpr ?_
  intro x y xy hy lo hi
  rw [nodes_join] at hy
  by_cases t : x < nodes a
  · rw [rank_join_left t] at hi
    exact False.elim ((rank_lt t).not_ge (by omega))
  rw [show y = nodes a + (y-nodes a) by omega,rank_join_right] at lo ⊢
  rw [show x = nodes a + (x-nodes a) by omega,rank_join_right] at hi
  exact Nat.add_lt_add_left (active (x := x-nodes a) (by omega) (by omega)
    (Nat.lt_of_add_lt_add_left lo) (Nat.le_of_add_le_add_left hi)) _

def joined (x : Placement (nodes a) (nodes c)) (y : Placement (nodes b) (nodes d)) :
    Placement (nodes (a.join b)) (nodes (c.join d)) := by
  refine ⟨fun j ↦ ⟨place x y j, ?_⟩, ?_⟩
  · rw [nodes_join]
    unfold place
    split <;> omega
  · intro i j ij
    change place x y i ≤ place x y j
    unfold place
    split <;> split
    · exact x.property ij
    · omega
    · omega
    · exact Nat.add_le_add_left (y.property (Nat.sub_le_sub_right ij _)) _

def splice (v : Layout a c × Layout b d) : Layout (a.join b) (c.join d) := by
  refine ⟨joined v.1.val v.2.val, ?_⟩
  intro i j ji ij
  change rank (c.join d) i.val < rank (c.join d) j.val at ij
  change barrier (a.join b) (place v.1.val v.2.val i) ≤ place v.1.val v.2.val j
  have hi := i.isLt.trans_eq (nodes_join c d)
  by_cases l : i.val < nodes c
  · have h : j.val < nodes c := lt_trans ji l
    rw [rank_join_left l,rank_join_left h] at ij
    rw [place,place,dite_eq_left l,dite_eq_left h]
    exact (early a b _ (Nat.le_of_lt_succ (v.1.val.val ⟨_,l⟩).isLt)).trans
      (v.1.property ⟨_,l⟩ ⟨_,h⟩ ji ij)
  rw [show i.val = nodes c + (i.val-nodes c) by omega, rank_join_right] at ij
  have r : ¬j.val < nodes c := by
    intro h
    rw [rank_join_left h] at ij
    have := rank_lt h
    omega
  rw [show j.val = nodes c + (j.val-nodes c) by omega, rank_join_right] at ij
  rw [place,place,dite_eq_right l,dite_eq_right r]
  exact (late a b _).trans (Nat.add_le_add_left (v.2.property
    ⟨i.val - nodes c,by omega⟩ ⟨j.val - nodes c,by omega⟩
    (Fin.mk_lt_mk.mpr (by omega)) (Nat.lt_of_add_lt_add_left ij)) _)

theorem splice_inj : Function.Injective (splice (a := a) (b := b) (c := c) (d := d)) := by
  intro v w e
  have h (i : Fin (nodes (c.join d))) :
      place v.1.val v.2.val i = place w.1.val w.2.val i :=
    congrArg (fun z ↦ (z.val.val i).val) e
  refine Prod.ext (Subtype.ext (Subtype.ext (funext fun i ↦ Fin.ext ?_)))
    (Subtype.ext (Subtype.ext (funext fun i ↦ Fin.ext ?_)))
  · have eq := h ⟨i.val,by rw [nodes_join]; omega⟩
    simpa only [place,dite_eq_left i.isLt] using eq
  · have eq := h ⟨nodes c + i.val,by rw [nodes_join]; omega⟩
    simpa [place] using eq

theorem layouts (a c : Forest) {m n : ℕ} (ha : nodes a = m) (hc : nodes c = n) :
    multiplicity (cell a ha) (cell c hc) = Nat.card (Layout a c) := by
  subst m n
  exact Profile.count _ _

theorem ways (p : Pair) : shuffles p = (Nat.card (Layout p.1 p.2.mirror) : ℝ) := by
  rw [shuffles,← cell_mirror,layouts]

def follow (p q : Pair) : Pair := (p.1.join q.1, q.2.join p.2)

theorem shuffles_follow (p q : Pair) :
    shuffles p * shuffles q ≤ shuffles (follow p q) := by
  simp only [ways,follow,mirror_join]
  rw [← Nat.cast_mul,← Nat.card_prod]
  exact Nat.cast_le.mpr (Nat.card_le_card_of_injective splice splice_inj)

end
end Domino.Motif.Context
