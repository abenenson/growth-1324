module

public import Growth1324.Lower.RoundedParents
public import Growth1324.Lower.AlignedTransfer

@[expose] public section

/-! # The lower bound, the printed objects of the renewal step

This file defines shapes, the numbers N^X and N^Y of selections, primitive words, the sums Γ_v(I) and U(v), the finite
table τ_{𝒯,r} and the map Φ_τ as they are printed. The lemmas after the definitions identify them with the objects of
the library, which works with an abstract list of tree types.

A forest is a list of trees. The letter `true` is the letter X and the letter `false` is the letter Y. A set of
vertices of F is a word b of length |F|, and a vertex is in the set if its letter is `true`. The word is in preorder
for the X-projection `projectX F b` and in postorder for the Y-projection `projectY F b`. `Roots F b` and `EndRoots F b`
say that the set contains all roots of F, in the two orders. -/

open Growth1324.Forest.Trace (Bits)
open Growth1324.Lower TreeGaps RoundedParents
open Growth1324.Lower.DecoratedStacks (B)
open scoped ENNReal

namespace PaperLower
noncomputable section

/-! ## Definitions -/

/-- A shape is a nonempty plane forest with at most m vertices. -/
abbrev Shape (m : ℕ) := {I : Forest // I ≠ [] ∧ size I ≤ m}

/-- A block is a nonempty sequence of at most m trees from the finite set 𝒯. -/
abbrev Block (m : ℕ) (𝒯 : Finset Tree) := {F : Forest // F ≠ [] ∧ F.length ≤ m ∧ ∀ a ∈ F, a ∈ 𝒯}

/-- N^X(F,I) is the number of selections of F with X-projection I. -/
def NX (F I : Forest) : ℕ := Nat.card {b : Bits // Roots F b ∧ projectX F b = I}

/-- N^Y(F,J) is the number of selections of F with Y-projection J. -/
def NY (F J : Forest) : ℕ := Nat.card {b : Bits // EndRoots F b ∧ projectY F b = J}

variable {m : ℕ}

/-- The forest J₁⋯J_ℓ of a list of shapes. -/
def word (J : List (Shape m)) : Forest := J.flatMap Subtype.val

/-- The word s is primitive for I and J₁, …, J_ℓ. The vertex of a letter X is a root if the letters X before it are
complete trees of I. The vertex of a letter Y is a root if it completes a tree of J₁⋯J_ℓ. -/
structure Primitive (I : Shape m) (J : List (Shape m)) (s : Bits) : Prop where
  /-- s is an allowed interleaving of I and J₁⋯J_ℓ. -/
  allowed : Legal I.val (word J) s
  /-- (P1) for X. Each X that is not a root of I comes directly after a Y. -/
  afterY : ∀ u v, s = u ++ true :: v → ¬ Boundary I.val (u.count true) → ∃ w, u = w ++ [false]
  /-- (P1) for Y. Each Y that is not a root of J₁⋯J_ℓ comes directly before an X. -/
  beforeX : ∀ u v, s = u ++ false :: v → ¬ Boundary (word J) (u.count false + 1) → ∃ w, v = true :: w
  /-- (P2) No nonempty proper prefix of s ends both after complete trees of I and after complete shapes J_i. Zero
  trees and zero shapes count as complete. -/
  whole : ∀ u v, s = u ++ v → u ≠ [] → v ≠ [] →
    ¬ (Boundary I.val (u.count true) ∧ ∃ K K', J = K ++ K' ∧ u.count false = size (word K))

/-- Γ_v(I) for h = 1-p, a sum in [0,∞] over all ℓ ≥ 0, all shapes J₁, …, J_ℓ and all primitive words. -/
def Gamma (p : ℝ) (v : Shape m → ℝ) (I : Shape m) : ℝ≥0∞ :=
  ∑' a : {a : List (Shape m) × Bits // Primitive I a.1 a.2},
    ENNReal.ofReal ((1 - p) ^ gaps I.val (word a.val.1) a.val.2 * (a.val.1.map v).prod)

theorem size_dots (j : ℕ) : size (List.replicate j leaf) = j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [List.replicate_succ,size_cons,ih,show half leaf = 1 from rfl,Nat.add_comm]

/-- The shape of j+1 single vertices. -/
def dots (j : Fin m) : Shape m :=
  ⟨List.replicate (j.val + 1) leaf,by simp,(size_dots _).trans_le j.isLt⟩

/-- U(v) is the sum of v over the shapes that consist of single vertices. -/
def U (v : Shape m → ℝ) : ℝ := ∑ j : Fin m, v (dots j)

/-- τ_{𝒯,r}(D,A), a finite sum over the trees of 𝒯. -/
def tauS (𝒯 : Finset Tree) (r : ℝ) (D A : Tree) : ℝ :=
  ∑ a ∈ 𝒯, B r [a] * NX [a] [A] * NY [a] [D]

instance shapeFinite : Finite (Shape m) := by
  have big : 2 ≤ m + 2 := Nat.le_add_left 2 m
  have : Finite (BlockRenewal.Index (trees big ∅)) := index_finite big ∅
  let f (I : Shape m) : BlockRenewal.Index (trees big ∅) :=
    ⟨I.val,I.property.1,I.property.2.trans (Nat.le_add_right m 2),trivial⟩
  have inj : Function.Injective f := by
    intro a b e
    have h := congrArg Subtype.val e
    exact Subtype.ext h
  exact Finite.of_injective f inj

instance shapeFintype : Fintype (Shape m) := Fintype.ofFinite _

instance blockFinite {𝒯 : Finset Tree} : Finite (Block m 𝒯) := by
  apply Set.finite_univ_iff.mp
  exact Set.Finite.of_injOn (f := fun F : Block m 𝒯 ↦ F.val) (fun F _ ↦ F.property.2)
    Subtype.val_injective.injOn (BlockRenewal.finite_words 𝒯.finite_toSet m)

instance blockFintype {𝒯 : Finset Tree} : Fintype (Block m 𝒯) := Fintype.ofFinite _

/-- Φ_τ(v)(J). The sum runs over the shapes I with as many trees as J, and the product over the pairs of trees of J
and I in the same place. It is used for v ≥ 0 with U(v) < 1, where each Γ_v(I) is finite. -/
def Phi (p : ℝ) (τ : Tree → Tree → ℝ) (v : Shape m → ℝ) (J : Shape m) : ℝ :=
  (1 - U v)⁻¹ * ∑ I : Shape m with I.val.length = J.val.length,
    (Gamma p v I).toReal * (List.zipWith τ J.val I.val).prod

/-! ## The objects of the library -/

variable (hm : 2 ≤ m) (𝒯 : Finset Tree)

/-- A shape as an index of the library. -/
def shapeEquiv : Shape m ≃ BlockRenewal.Index (trees hm 𝒯) where
  toFun I := ⟨I.val,I.property.1,I.property.2,trivial⟩
  invFun I := ⟨I.val,I.property.1,I.property.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A function on shapes as a vector of the library. -/
def pull (v : Shape m → ℝ) : BlockRenewal.Index (trees hm 𝒯) → ℝ :=
  fun i ↦ v ((shapeEquiv hm 𝒯).symm i)

theorem pull_nonneg {v : Shape m → ℝ} (hv : 0 ≤ v) : 0 ≤ pull hm 𝒯 v := fun _ ↦ hv _

theorem word_shapes (J : List (Shape m)) :
    BlockRenewal.shapes (J.map (shapeEquiv hm 𝒯)) = word J := by
  induction J with
  | nil => rfl
  | cons I J ih =>
    exact congrArg (fun F : Forest ↦ I.val ++ F) ih

theorem size_word (J : List (Shape m)) : size (word J) = (J.map fun I ↦ size I.val).sum := by
  induction J with
  | nil => rfl
  | cons I J ih =>
    change size (I.val ++ word J) = size I.val + (J.map fun I ↦ size I.val).sum
    rw [size_append,ih]

theorem marked_iff {F G : Forest} {s : Bits} (j : Join F G s) :
    BlockRenewal.Marked (BlockRenewal.physical F G) s ↔
      (∀ u v, s = u ++ true :: v → ¬ Boundary F (u.count true) → ∃ w, u = w ++ [false]) ∧
      ∀ u v, s = u ++ false :: v → ¬ Boundary G (u.count false + 1) → ∃ w, v = true :: w := by
  constructor
  · intro h
    constructor
    · intro u v e nb
      rcases List.eq_nil_or_concat u with rfl | ⟨w,b,rfl⟩
      · exact (nb (boundary_zero F)).elim
      cases b with
      | false => exact ⟨w,by simp⟩
      | true =>
        have a : Boundary F ((w ++ [true]).count true) := h w true v (by simpa using e)
        exact (nb (by simpa using a)).elim
    · intro u v e nb
      cases v with
      | nil =>
        have num := j.2
        rw [e,List.count_append,List.count_singleton_self] at num
        exact (nb (num ▸ boundary_end G)).elim
      | cons b v =>
        cases b with
        | true => exact ⟨v,rfl⟩
        | false =>
          have a : Boundary G ((u ++ [false]).count false) := h u false v e
          exact (nb (by simpa using a)).elim
  · rintro ⟨x,y⟩ u b v e
    cases b with
    | false =>
      change Boundary G ((u ++ [false]).count false)
      by_contra nb
      obtain ⟨w,hw⟩ := y u (false :: v) e (by simpa using nb)
      exact Bool.false_ne_true (List.cons.inj hw).1
    | true =>
      change Boundary F ((u ++ [true]).count true)
      by_contra nb
      obtain ⟨w,hw⟩ := x (u ++ [true]) v (by simpa using e) nb
      have last := (List.append_inj' hw rfl).2
      exact Bool.false_ne_true (List.cons.inj last).1.symm

theorem ends_word (J : List (Shape m)) (n : ℕ) :
    BlockRenewal.AtEnd (fun i ↦ BlockRenewal.vertices (trees hm 𝒯) i.val) (J.map (shapeEquiv hm 𝒯)) n ↔
      ∃ K K', J = K ++ K' ∧ n = size (word K) := by
  rw [BlockRenewal.at_map]
  constructor
  · rintro ⟨K,⟨K',e⟩,h⟩
    exact ⟨K,K',e.symm,h.trans (size_word K).symm⟩
  · rintro ⟨K,K',e,h⟩
    exact ⟨K,⟨K',e.symm⟩,h.trans (size_word K)⟩

theorem trees_physical (I J : Forest) :
    BlockRenewal.treeEnds (trees hm 𝒯) I J = BlockRenewal.physical I J := by
  rw [BlockRenewal.physical,BlockRenewal.at_tree,BlockRenewal.at_tree]
  rfl

theorem test_iff (I : BlockRenewal.Index (trees hm 𝒯)) (J : List (BlockRenewal.Index (trees hm 𝒯)))
    (s : Bits) : (reading hm 𝒯).test I J s ↔
      ¬ Growth1324.Forest.Bundle.Crossing (contour I.val (BlockRenewal.shapes J) s) := by
  have a := forest_id hm 𝒯 I.val
  have b := forest_id hm 𝒯 (BlockRenewal.shapes J)
  exact iff_of_eq (congrArg₂ (fun F G : Forest ↦ ¬ Growth1324.Forest.Bundle.Crossing (contour F G s)) a b)

/-- Primitive words are the primitive words of the library. -/
theorem primitive_iff (I : Shape m) (J : List (Shape m)) (s : Bits) :
    Primitive I J s ↔ BlockRenewal.IsPrimitive (reading hm 𝒯).test (shapeEquiv hm 𝒯 I)
      (J.map (shapeEquiv hm 𝒯)) s := by
  have simple : BlockRenewal.Simple (BlockRenewal.blockEnds (shapeEquiv hm 𝒯 I)
      (J.map (shapeEquiv hm 𝒯))) s ↔ ∀ u v, s = u ++ v → u ≠ [] → v ≠ [] →
        ¬ (Boundary I.val (u.count true) ∧ ∃ K K', J = K ++ K' ∧ u.count false = size (word K)) := by
    have both (u : Bits) : BlockRenewal.both (BlockRenewal.blockEnds (shapeEquiv hm 𝒯 I)
        (J.map (shapeEquiv hm 𝒯))) u ↔
          (Boundary I.val (u.count true) ∧ ∃ K K', J = K ++ K' ∧ u.count false = size (word K)) := by
      rw [BlockRenewal.at_tree]
      exact and_congr Iff.rfl (ends_word hm 𝒯 J _)
    constructor
    · intro h u v e nu nv cut
      rcases h u ⟨v,e.symm⟩ ((both u).mpr cut) with a | a
      · exact nu a
      · rw [a] at e
        exact nv (List.append_right_eq_self.mp e.symm)
    · rintro h u ⟨v,e⟩ cut
      by_contra no
      obtain ⟨a,b⟩ := not_or.mp no
      refine h u v e.symm a (fun z ↦ b ?_) ((both u).mp cut)
      rw [← e,z,List.append_nil]
  constructor
  · intro a
    have j := join_iff.mpr a.allowed.1
    refine ⟨j.1,?_,?_,simple.mpr a.whole,?_⟩
    · rw [word_shapes]
      exact j.2
    · rw [word_shapes]
      change BlockRenewal.Marked (BlockRenewal.treeEnds (trees hm 𝒯) I.val (word J)) s
      rw [trees_physical]
      exact (marked_iff j).mpr ⟨a.afterY,a.beforeX⟩
    · rw [test_iff,word_shapes]
      exact a.allowed.2
  · intro a
    have left : s.count true = size I.val := a.left
    have right : s.count false = size (word J) := by
      have h := a.right
      rw [word_shapes] at h
      exact h
    have marked : BlockRenewal.Marked (BlockRenewal.physical I.val (word J)) s := by
      have h := a.marked
      rw [word_shapes] at h
      change BlockRenewal.Marked (BlockRenewal.treeEnds (trees hm 𝒯) I.val (word J)) s at h
      rwa [trees_physical] at h
    have crossing := (test_iff hm 𝒯 _ _ s).mp a.restricted
    rw [word_shapes] at crossing
    obtain ⟨x,y⟩ := (marked_iff ⟨left,right⟩).mp marked
    exact ⟨⟨join_iff.mp ⟨left,right⟩,crossing⟩,x,y,simple.mp a.simple⟩

theorem pay_real {A : Type} {w : A → ℝ} (hw : ∀ a, 0 ≤ w a) (l : List A) :
    0 ≤ (l.map w).prod ∧ BlockRenewal.pay (BlockRenewal.nn w) l = ENNReal.ofReal (l.map w).prod := by
  induction l with
  | nil => exact ⟨zero_le_one,ENNReal.ofReal_one.symm⟩
  | cons a l ih =>
    rw [List.map_cons,List.prod_cons,ENNReal.ofReal_mul (hw a),BlockRenewal.pay_cons,ih.2]
    exact ⟨mul_nonneg (hw a) ih.1,rfl⟩

theorem projected_gaps (p : ℝ) {I J : Forest} {s : Bits} (j : Join I J s) :
    BlockRenewal.projectedV (trees hm 𝒯) p I J s = (1 - p) ^ gaps I J s := by
  change (1 - p) ^ (I.length + J.length - BlockRenewal.cuts (BlockRenewal.treeEnds (trees hm 𝒯) I J) s) = _
  rw [trees_physical,BlockRenewal.physical_cuts]
  have h := k_add_gaps j
  congr 1
  omega

/-- Γ_v(I) is the sum over primitive words of the library. -/
theorem gamma_eq {p : ℝ} (hp : p ≤ 1) {v : Shape m → ℝ} (hv : 0 ≤ v) (I : Shape m) :
    Gamma p v I = BlockRenewal.C (reading hm 𝒯).test p (pull hm 𝒯 v) (shapeEquiv hm 𝒯 I) := by
  let e : {a : List (Shape m) × Bits // Primitive I a.1 a.2} ≃
      BlockRenewal.Prim (reading hm 𝒯).test (shapeEquiv hm 𝒯 I) :=
    Equiv.subtypeEquiv (Equiv.prodCongr (Equiv.listEquivOfEquiv (shapeEquiv hm 𝒯)) (Equiv.refl _))
      fun a ↦ primitive_iff hm 𝒯 I a.1 a.2
  rw [Gamma,BlockRenewal.C,← e.tsum_eq]
  refine tsum_congr ?_
  rintro ⟨⟨J,s⟩,ok⟩
  have j := join_iff.mpr ok.allowed.1
  change ENNReal.ofReal ((1 - p) ^ gaps I.val (word J) s * (J.map v).prod) =
    ENNReal.ofReal (BlockRenewal.projectedV (trees hm 𝒯) p I.val
      (BlockRenewal.shapes (J.map (shapeEquiv hm 𝒯))) s) *
      BlockRenewal.pay (BlockRenewal.nn (pull hm 𝒯 v)) (J.map (shapeEquiv hm 𝒯))
  have same : (J.map (shapeEquiv hm 𝒯)).map (pull hm 𝒯 v) = J.map v := by
    rw [List.map_map]
    rfl
  rw [word_shapes,projected_gaps hm 𝒯 p j,(pay_real (pull_nonneg hm 𝒯 hv) _).2,same,
    ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr hp) _)]

theorem u_eq (v : Shape m → ℝ) : U v = BlockRenewal.U (pull hm 𝒯 v) := by
  have h : ∑' j : Fin m, v (dots j) = U v := tsum_fintype _
  exact h.symm

theorem u_nonneg {v : Shape m → ℝ} (hv : 0 ≤ v) : 0 ≤ U v := Finset.sum_nonneg fun _ _ ↦ hv _

theorem nx_eq (F I : Forest) : NX F I = Nat.card (Masks true F I) := rfl
theorem ny_eq (F I : Forest) : NY F I = Nat.card (Masks false F I) := rfl

theorem card_single (x : Bool) (t a : Tree) :
    Nat.card (Masks x [t] [a]) = Nat.card (OnePick x t a) := by
  rw [← Nat.card_congr (maskEquiv x [t] [a]),count_cons,count_empty,mul_one]

/-- τ_{𝒯,r} is the table of the library with the trees of 𝒯. -/
theorem table_eq (r : ℝ) (D A : Tree) :
    tauS 𝒯 r D A = AlignedTransfer.T (trees hm 𝒯) r D A := by
  have sum : ∑' a : 𝒯, B r [a.val] * NX [a.val] [A] * NY [a.val] [D] =
      ∑ a : 𝒯, B r [a.val] * NX [a.val] [A] * NY [a.val] [D] := tsum_fintype _
  refine (Finset.sum_coe_sort 𝒯 fun a ↦ B r [a] * NX [a] [A] * NY [a] [D]).symm.trans (sum.symm.trans ?_)
  change _ = ∑' a : 𝒯, B r [a.val] * (Nat.card (OnePick true a.val A) : ℝ) * (Nat.card (OnePick false a.val D) : ℝ)
  refine tsum_congr fun a ↦ ?_
  rw [nx_eq,ny_eq,card_single,card_single]

theorem tensor_eq {A : Type} (K : A → A → ℝ) (J I : List A) :
    AlignedTransfer.tensor K J I = if I.length = J.length then (List.zipWith K J I).prod else 0 := by
  induction J generalizing I with
  | nil => cases I <;> simp [AlignedTransfer.tensor]
  | cons d J ih =>
    cases I with
    | nil => simp [AlignedTransfer.tensor]
    | cons a I =>
      rw [AlignedTransfer.tensor,ih]
      by_cases h : I.length = J.length <;> simp [h]

/-- The sum over all indices is the sum over the shapes with as many trees as J. -/
theorem kernel_sum (K : Tree → Tree → ℝ) (a : Shape m → ℝ) (J : Shape m) :
    AlignedTransfer.applyKernel (D := trees hm 𝒯) (AlignedTransfer.tensor K) (pull hm 𝒯 a)
      (shapeEquiv hm 𝒯 J) =
      ∑ I : Shape m with I.val.length = J.val.length, a I * (List.zipWith K J.val I.val).prod := by
  rw [AlignedTransfer.applyKernel,← (shapeEquiv hm 𝒯).tsum_eq,tsum_fintype,Finset.sum_filter]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  change AlignedTransfer.tensor K J.val I.val * a I = _
  rw [tensor_eq]
  split <;> ring

end
end PaperLower
