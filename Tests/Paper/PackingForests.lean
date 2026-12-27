import Growth1324.Lower.Finite.Units.ManyUnits
import Growth1324.Lower.JoiningCell.TransferBound
import Growth1324.Lower.Staircase.BoundedWeight
import Tests.Paper.SecondHalfDefinitions

/-! # Section 4.2, Lemma 15, chains of plane forests

The lemma for sequences of plane forests and the numbers B(T,U) of the page. The library counts the same chains with
cells that are stored as permutations. -/

namespace PaperLower
open Domino Domino.Motif Domino.Checker.Direct.Cuts
open Finset
noncomputable section

variable {z : ℝ} {m : ℕ}

/-! ### The definitions of the page -/

/-- The plane forests whose size is in s. The set s may contain 0, and then the empty forest is one of them. -/
abbrev SizedForest (s : Finset ℕ) := {F : Forest // nodes F ∈ s}

theorem sized_finite (s : Finset ℕ) : {F : Forest | nodes F ∈ s}.Finite :=
  (layer (s.sup id + 1)).finite_toSet.subset fun F h ↦
    mem_coe.mpr (mem_layer.mpr (Nat.lt_add_one_of_le (Finset.le_sup (f := id) (show nodes F ∈ s from h))))

instance (s : Finset ℕ) : Fintype (SizedForest s) := (sized_finite s).fintype

/-- B(F₁,F₂) B(F₂,F₃) ⋯ B(F_{m-1},F_m), the number of ways to interleave all neighbours in the chain F₁, …, F_m. In Lean
the forests have the numbers 0, …, m-1. If m ≤ 1, the product is empty and equal to 1. -/
def interleavings (F : Fin m → Forest) : ℝ :=
  ∏ i : Fin (m-1), B₂ (F ⟨i.val,i.isLt.trans_le (Nat.sub_le m 1)⟩) (F ⟨i.val+1,Nat.add_lt_of_lt_sub i.isLt⟩)

/-! ### Forests and cells -/

/-- The cell of a forest contains the same information, and the numbers of interleavings agree. -/
private theorem B₂_cells (T U : Forest) {n : ℕ} (h : nodes T = n) :
    B₂ T U = (Domino.multiplicity (cell T h) (middle U.mirror).2 : ℝ) := by
  subst h
  exact congrArg (fun q ↦ ((Domino.multiplicity (cell T rfl) q : ℕ) : ℝ)) (cell_mirror U.mirror rfl).symm

private theorem B₂_nil (U : Forest) : B₂ .nil U = 1 := by
  have e := Eight.allCount_eq .nil U
  rw [Eight.blank_count,Nat.cast_one] at e
  exact e.symm

/-- The total weight of all ways to continue a chain by m forests after the forest F. -/
private def continued (z : ℝ) (s : Finset ℕ) : ℕ → Forest → ℝ
  | 0, _ => 1
  | m+1, F => ∑ G : SizedForest s, z^nodes G.val * (B₂ F G.val * continued z s m G.val)

private theorem steps_nonneg (hz : 0 ≤ z) (s : Finset ℕ) (m : ℕ) :
    ∀ n (p : Domino.Cell n false), 0 ≤ (Domino.Transfer.step z s)^[m] 1 n p := by
  induction m with
  | zero =>
    intro n p
    simp
  | succ m ih =>
    intro n p
    rw [Function.iterate_succ_apply']
    exact Domino.Transfer.step_nn hz (fun k _ ↦ ih k) n p

/-- The `Fintype` instance is an ordinary argument here, because the library uses its own instance for cells. -/
private theorem mem_whole {α : Type} (i : Fintype α) (x : α) : x ∈ @univ α i := @mem_univ α i x

private theorem continued_le (hz : 0 ≤ z) (s : Finset ℕ) (m : ℕ) :
    ∀ (F : Forest) {n : ℕ} (e : nodes F = n),
      continued z s m F ≤ (Domino.Transfer.step z s)^[m] 1 n (cell F e) := by
  induction m with
  | zero =>
    intro F n e
    simp [continued]
  | succ m ih =>
    intro F n e
    rw [Function.iterate_succ_apply',Domino.Transfer.step,continued]
    simp only [mul_sum]
    rw [sum_sigma']
    classical
    refine sum_le_sum_of_injOn (fun G : SizedForest s ↦ middle G.val.mirror) ?_ ?_ ?_ ?_
    · intro G _ H _ h
      have g := congrArg Forest.mirror (middle_inj h)
      rw [Forest.mirror_mirror,Forest.mirror_mirror] at g
      exact Subtype.ext g
    · intro a ha
      obtain ⟨G,_,rfl⟩ := mem_image.mp ha
      refine mem_sigma.mpr ⟨?_,mem_whole _ _⟩
      change nodes G.val.mirror ∈ s
      rw [nodes_mirror]
      exact G.property
    · intro G _
      have next : continued z s m G.val ≤
          (Domino.Transfer.step z s)^[m] 1 _ (middle G.val.mirror).2 :=
        (congrArg (continued z s m) (Forest.mirror_mirror G.val)).symm.trans_le
          (ih G.val.mirror.mirror (nodes_mirror G.val.mirror))
      have size : z^nodes G.val = z^(middle G.val.mirror).1 :=
        congrArg (fun k : ℕ ↦ z^k) (nodes_mirror G.val).symm
      rw [size,B₂_cells F G.val e]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left next (Nat.cast_nonneg _)) (pow_nonneg hz _)
    · intro a _ _
      exact mul_nonneg (pow_nonneg hz _) (mul_nonneg (Nat.cast_nonneg _) (steps_nonneg hz s m _ _))

/-! ### Sequences of forests -/

private theorem cons_val {s : Finset ℕ} (H : SizedForest s) (F : Fin m → SizedForest s) (k : Fin (m+1)) :
    ((Fin.cons H F : Fin (m+1) → SizedForest s) k).val =
      (Fin.cons H.val (fun j ↦ (F j).val) : Fin (m+1) → Forest) k := by
  cases k using Fin.cases with
  | zero => rfl
  | succ i => rfl

private theorem sum_continued (z : ℝ) (s : Finset ℕ) (m : ℕ) (G : Forest) :
    ∑ F : Fin m → SizedForest s, z^(∑ i, nodes (F i).val) *
      ∏ i : Fin m, B₂ ((Fin.cons G (fun j ↦ (F j).val) : Fin (m+1) → Forest) i.castSucc) (F i).val =
        continued z s m G := by
  induction m generalizing G with
  | zero => simp [continued]
  | succ m ih =>
    rw [Domino.Transport.Batch.cons_sum,continued]
    refine sum_congr rfl fun H _ ↦ ?_
    rw [← ih H.val,mul_sum,mul_sum]
    refine sum_congr rfl fun F _ ↦ ?_
    have before (i : Fin m) :
        (Fin.cons G (fun j ↦ ((Fin.cons H F : Fin (m+1) → SizedForest s) j).val) : Fin (m+1+1) → Forest)
          i.succ.castSucc = (Fin.cons H.val (fun j ↦ (F j).val) : Fin (m+1) → Forest) i.castSucc := by
      rw [Fin.castSucc_succ,Fin.cons_succ]
      exact cons_val H F i.castSucc
    rw [Fin.sum_univ_succ,Fin.prod_univ_succ]
    simp only [before,Fin.castSucc_zero,Fin.cons_zero,Fin.cons_succ,pow_add]
    ring

/-- The empty forest in front of a chain changes nothing. -/
private theorem after_empty (F : Fin m → Forest) :
    ∏ i : Fin m, B₂ ((Fin.cons .nil F : Fin (m+1) → Forest) i.castSucc) (F i) = interleavings F := by
  cases m with
  | zero => exact (Fin.prod_univ_zero _).trans (Fin.prod_univ_zero _).symm
  | succ m =>
    have h : ∏ i : Fin m, B₂ ((Fin.cons .nil F : Fin (m+1+1) → Forest) i.succ.castSucc) (F i.succ) =
        interleavings F := by
      change _ = ∏ i : Fin m, B₂ (F i.castSucc) (F i.succ)
      exact prod_congr rfl fun i _ ↦ by rw [Fin.castSucc_succ,Fin.cons_succ]
    rw [Fin.prod_univ_succ,h,Fin.castSucc_zero,Fin.cons_zero,B₂_nil,one_mul]

/-! ### Lemma 15 -/

/-- Lemma 15 for plane forests. Let Lz < 1, and let s be a finite set of permitted sizes, which may contain 0. The sum
runs over all sequences F₁, …, F_m of plane forests with sizes in s. A sequence counts z^n times the number of ways to
interleave its neighbours, where n is the sum of the sizes. So the sum is the total weight of all chains of m forests,
and it is at most (1-Lz)^{-m}. The page has z = 1/g, and here z is any number with z ≥ 0. -/
theorem packing_forests (hz : 0 ≤ z) (hl : stanleyWilf1324 * z < 1) (s : Finset ℕ) (m : ℕ) :
    ∑ F : Fin m → SizedForest s, z^(∑ i, nodes (F i).val) * interleavings (fun i ↦ (F i).val) ≤
      ((1 - stanleyWilf1324 * z)⁻¹)^m := by
  have total : ∑ F : Fin m → SizedForest s, z^(∑ i, nodes (F i).val) * interleavings (fun i ↦ (F i).val) =
      continued z s m .nil := by
    rw [← sum_continued]
    exact sum_congr rfl fun F _ ↦ congrArg (z^(∑ i, nodes (F i).val) * ·) (after_empty fun i ↦ (F i).val).symm
  have bound := Domino.Transfer.uniform_bound hz hl s m 0 (cell .nil rfl)
  rw [pow_zero,one_mul] at bound
  exact total.trans_le ((continued_le hz s m .nil rfl).trans bound)

/-- info: 'PaperLower.packing_forests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms packing_forests

end
end PaperLower
