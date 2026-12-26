module

public import Growth1324.Lower.JoiningCell.ForestKernel
public import Growth1324.Lower.Staircase.JointKernel

/-! # From an ordered forest to its staircase cell

The entry at a postorder index is the preorder rank of that vertex.
The first root is the minimum and separates children from siblings.
Reversing and exchanging the two orders mirrors the forest.
-/
@[expose] public section
namespace Domino.Checker.Direct.Cuts
open Forest
noncomputable section
variable {i j k n : ℕ} {c f d s : Forest}

def rank : Forest → ℕ → ℕ
  | .nil, _ => 0
  | .node c f, i =>
    if i < nodes c then rank c i + 1 else
    if i = nodes c then 0 else nodes c + 1 + rank f (i-(nodes c+1))

theorem first_rank (c f : Forest) : rank (.node c f) (nodes c) = 0 := by
  simp [rank]

theorem child_rank (h : i < nodes c) (f : Forest) :
    rank (.node c f) i = rank c i + 1 := by rw [rank,ite_eq_left h]

theorem next_rank (c f : Forest) (i : ℕ) :
    rank (.node c f) (nodes c+1+i) = nodes c+1+rank f i := by
  rw [rank,ite_eq_right (by omega),ite_eq_right (by omega),Nat.add_sub_cancel_left]

theorem rank_lt (h : i < nodes f) : rank f i < nodes f := by
  induction f generalizing i with
  | nil => simp [nodes] at h
  | node c f hc hf =>
    rw [nodes] at h ⊢
    rw [rank]
    split_ifs with hi he
    · have := hc hi; omega
    · omega
    · have := hf (i := i-(nodes c+1)) (by omega); omega

theorem clean_rank (f : Forest) (ij : i < j) (jk : j < k) (hk : k < nodes f)
    (h : rank f j < rank f k) (e : rank f k < rank f i) : False := by
  induction f generalizing i j k with
  | nil => simp [nodes] at hk
  | node c f hc hf =>
    rw [nodes] at hk
    by_cases ck : k < nodes c
    · rw [child_rank ck,child_rank (show i < nodes c by omega)] at e
      rw [child_rank ck,child_rank (show j < nodes c by omega)] at h
      exact hc ij jk ck (by omega) (by omega)
    by_cases fi : nodes c < i
    · rw [rank,rank] at h e
      simp only [ite_eq_right (show ¬j < nodes c by omega),ite_eq_right ck,
        ite_eq_right fi.not_gt,ite_eq_right (show i ≠ nodes c by omega),
        ite_eq_right (show j ≠ nodes c by omega),ite_eq_right (show k ≠ nodes c by omega)] at h e
      exact hf (i := i-(nodes c+1)) (j := j-(nodes c+1)) (k := k-(nodes c+1))
        (by omega) (by omega) (by omega) (by omega) (by omega)
    by_cases he : k = nodes c
    · rw [he,first_rank] at h; omega
    rw [rank,ite_eq_right ck,ite_eq_right he,rank] at e
    split at e
    · rename_i hi; have := rank_lt hi; omega
    · split at e <;> omega

theorem nodes_join (x y : Forest) : nodes (x.join y) = nodes x + nodes y := by
  induction x <;> simp_all [join,nodes]; omega

theorem rank_join_left (h : i < nodes f) (s : Forest) : rank (f.join s) i = rank f i := by
  induction f generalizing i with
  | nil => simp [nodes] at h
  | node c f _ ih =>
    rw [nodes] at h
    rw [join,rank,rank]
    split_ifs <;> first | rfl | rw [ih (by omega)]

theorem rank_join_right (f s : Forest) (i : ℕ) :
    rank (f.join s) (nodes f + i) = nodes f + rank s i := by
  induction f with
  | nil => simp [join,nodes]
  | node c f _ ih =>
    rw [join,nodes,show nodes c + nodes f + 1 + i = nodes c+1+(nodes f+i) by omega,next_rank,ih]
    omega

theorem reversed (h : i < nodes f) :
    rank f.mirror (nodes f-1-rank f i) = nodes f-1-i := by
  induction f generalizing i with
  | nil => simp [nodes] at h
  | node c f hc hf =>
    rw [nodes] at h
    rw [Forest.mirror,nodes]
    rcases lt_trichotomy i (nodes c) with hi|hi|hi
    · have ht := rank_lt hi
      rw [child_rank hi,show nodes c + nodes f + 1 - 1 - (rank c i+1) =
        nodes f.mirror + (nodes c-1-rank c i) by rw [nodes_mirror]; omega,
        rank_join_right,child_rank (by rw [nodes_mirror]; omega),hc hi,nodes_mirror]
      omega
    · subst i
      rw [first_rank,show nodes c+nodes f+1-1-0 = nodes f.mirror+nodes c.mirror by
        rw [nodes_mirror,nodes_mirror]; omega,rank_join_right,first_rank,nodes_mirror]
      omega
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
      have hk : k < nodes f := by omega
      have ht := rank_lt hk
      rw [next_rank,show nodes c+nodes f+1-1-(nodes c+1+rank f k) =
        nodes f-1-rank f k by omega,rank_join_left (by rw [nodes_mirror]; omega),hf hk]
      omega

theorem rank_inj (hi : i < nodes f) (hj : j < nodes f) (he : rank f i = rank f j) : i = j := by
  have e := reversed hi
  rw [he,reversed hj] at e
  omega

theorem shape (h : nodes f = nodes s) (e : ∀ i < nodes f, rank f i = rank s i) : f = s := by
  induction f generalizing s with
  | nil => cases s <;> simp_all [nodes]
  | node c f hc hf =>
    cases s with
    | nil => simp [nodes] at h
    | node d s =>
      have h' := h
      rw [nodes,nodes] at h'
      have hd : nodes c = nodes d := by
        apply rank_inj (f := .node d s) (by rw [nodes]; omega) (by rw [nodes]; omega)
        rw [← e (nodes c) (by rw [nodes]; omega),first_rank,first_rank]
      have eq : c = d := by
        apply hc hd
        intro i hi
        have he := e i (by rw [nodes]; omega)
        rw [child_rank hi,child_rank (hi.trans_eq hd)] at he
        omega
      subst d
      congr 1
      apply hf (by omega)
      intro i hi
      have he := e (nodes c+1+i) (by rw [nodes]; omega)
      rw [next_rank,next_rank] at he
      omega

def cell (f : Forest) (h : nodes f = n) : Cell n false := by
  let v : Fin n → Fin n := fun x ↦ ⟨rank f x.val, (rank_lt (x.isLt.trans_eq h.symm)).trans_eq h⟩
  have hi : Function.Injective v := fun x y e ↦ Fin.ext
    (rank_inj (x.isLt.trans_eq h.symm) (y.isLt.trans_eq h.symm) (congrArg Fin.val e))
  refine ⟨Equiv.ofBijective v (Finite.injective_iff_bijective.mp hi),?_,by simp⟩
  intro i j k ij jk hk e t
  exact clean_rank f ij jk (hk.trans_eq h.symm) e t

theorem cell_inj {h : nodes f = n} {e : nodes s = n} (he : cell f h = cell s e) : f = s := by
  refine shape (h.trans e.symm) fun i hi ↦ ?_
  exact congrArg (fun p : Cell n false ↦ (p.val ⟨i,hi.trans_eq h⟩).val) he

theorem cell_mirror (f : Forest) (h : nodes f = n) :
    cell f.mirror ((nodes_mirror f).trans h) = Domino.mirror (cell f h) := by
  apply Subtype.ext
  apply Equiv.ext
  intro i
  obtain ⟨j,rfl⟩ := (Fin.revPerm.surjective i)
  obtain ⟨k,rfl⟩ := (cell f h).val.surjective j
  rw [mirror_val]
  change _ = ((cell f h).val.symm (((cell f h).val k).rev.rev)).rev
  rw [Fin.rev_rev,Equiv.symm_apply_apply]
  apply Fin.ext
  change rank f.mirror (n-(rank f k.val+1)) = n-(k.val+1)
  have he := reversed (k.isLt.trans_eq h.symm)
  rw [h] at he
  rwa [show n-(rank f k.val+1) = n-1-rank f k.val by omega,show n-(k.val+1) = n-1-k.val by omega]

end
end Domino.Checker.Direct.Cuts
