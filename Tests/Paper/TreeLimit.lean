module

public import Tests.Paper.ShapeSums
public import Growth1324.Lower.TreeCoefficients.Endpoint

@[expose] public section

/-! # The lower bound, the coefficients τ_p for all trees

This file proves the lemma on the limit of the finite tables τ_{𝒯,r} and the formula that expresses τ_p by the sums
Z(A,D) over child forests. -/

open Growth1324.Forest.Trace (Bits)
open Growth1324.Lower TreeGaps RoundedParents
open Growth1324.Lower.DecoratedStacks (B)
open Filter Topology

namespace PaperLower
noncomputable section

/-! ## Definitions -/

/-- τ_p(D,A) = ∑_a β_p(a) N^X(a,A) N^Y(a,D), where a runs over all trees. -/
def tau (p : ℝ) (D A : Tree) : ℝ := ∑' a : Tree, B p [a] * NX [a] [A] * NY [a] [D]

/-- There are finitely many trees with at most n+1 vertices. The number of vertices of a tree a is `half a`. -/
theorem trees_finite (n : ℕ) : {a : Tree | half a ≤ n + 1}.Finite := by
  refine (TreeCoefficients.alphabet n).finite_toSet.subset fun a h ↦ ?_
  obtain ⟨F,rfl⟩ := children a
  exact Finset.mem_image.mpr ⟨F,TreeCoefficients.bounded_iff.mpr (Nat.le_of_succ_le_succ
    ((half_node F).symm.trans_le h)),rfl⟩

/-- The set 𝒯_n of all trees with at most n+1 vertices. -/
def treesUpTo (n : ℕ) : Finset Tree := (trees_finite n).toFinset

/-- The forests F with two sets M and M' of vertices, also without roots, such that (F,M) has the X-projection A and
(F,M') has the Y-projection D. -/
abbrev Marks (A D : Forest) := Σ F : Forest,
  {M : Bits // M.length = size F ∧ projectX F M = A} × {M : Bits // M.length = size F ∧ projectY F M = D}

/-- Z(A,D) is the sum of p^(2|F|) over all these forests and pairs of sets. -/
def sumZ (p : ℝ) (A D : Forest) : ℝ := ∑' u : Marks A D, p ^ (2 * size u.1)

/-! ## Comparison with the library -/

theorem trees_alphabet (n : ℕ) : treesUpTo n = TreeCoefficients.alphabet n := by
  ext a
  rw [treesUpTo,Set.Finite.mem_toFinset]
  obtain ⟨F,rfl⟩ := children a
  constructor
  · intro h
    exact Finset.mem_image.mpr ⟨F,TreeCoefficients.bounded_iff.mpr (Nat.le_of_succ_le_succ
      ((half_node F).symm.trans_le h)),rfl⟩
  · intro h
    obtain ⟨G,hG,e⟩ := Finset.mem_image.mp h
    obtain rfl := node_inj e
    exact (half_node G).trans_le (Nat.succ_le_succ (TreeCoefficients.bounded_iff.mp hG))

theorem node_number (x : Bool) (F A : Forest) :
    Nat.card (Masks x [node F] [node A]) = TreeCoefficients.count x F A :=
  (card_single x (node F) (node A)).trans (Nat.card_congr (childEquiv x F A))

/-- A tree is the same as its child forest. -/
def nodeEquiv : Forest ≃ Tree :=
  Equiv.ofBijective node ⟨node_inj,fun a ↦ (children a).imp fun _ h ↦ h.symm⟩

theorem tau_sum {p : ℝ} (hp : 0 < p) (hq : p < 1 / 2) (D A : Forest) :
    HasSum (fun a : Tree ↦ B p [a] * NX [a] [node A] * NY [a] [node D]) (TreeCoefficients.T p D A) := by
  refine nodeEquiv.hasSum_iff.mp ((TreeCoefficients.sum_tree hp hq D A).congr_fun fun F ↦ ?_)
  change B p [node F] * (NX [node F] [node A] : ℝ) * (NY [node F] [node D] : ℝ) = _
  rw [nx_eq,ny_eq,node_number,node_number]

theorem tau_eq {p : ℝ} (hp : 0 < p) (hq : p < 1 / 2) (D A : Tree) :
    tau p D A = TreeCoefficients.T p (MaskedJoins.children D) (MaskedJoins.children A) := by
  obtain ⟨D,rfl⟩ := children D
  obtain ⟨A,rfl⟩ := children A
  rw [node_eq,MaskedJoins.children_node,MaskedJoins.children_node]
  exact (tau_sum hp hq D A).tsum_eq

theorem sumZ_sum {p : ℝ} (hp : 0 < p) (hq : p < 1 / 2) (A D : Forest) :
    HasSum (fun u : Marks A D ↦ p ^ (2 * size u.1)) (TreeCoefficients.Z p A D) := by
  refine (TreeCoefficients.sum_joint hp hq A D).congr_fun fun u ↦ ?_
  exact pow_mul p 2 (size u.1)

/-- The lemma on the limit. Let 0 < p < 1/2 and let D, A be trees.
(i) The series τ_p(D,A) over all trees converges.
(ii) If 0 < r_n < p for all n and r_n → p, and if 𝒯_n is the set of all trees with at most n+1 vertices, then
τ_{𝒯_n,r_n}(D,A) → τ_p(D,A). -/
theorem lemma_limit {p : ℝ} (hp : 0 < p) (hq : p < 1 / 2) (D A : Tree) :
    (Summable fun a : Tree ↦ B p [a] * NX [a] [A] * NY [a] [D]) ∧
    ∀ r : ℕ → ℝ, (∀ n, 0 < r n ∧ r n < p) → Tendsto r atTop (𝓝 p) →
      Tendsto (fun n ↦ tauS (treesUpTo n) (r n) D A) atTop (𝓝 (tau p D A)) := by
  constructor
  · obtain ⟨D,rfl⟩ := children D
    obtain ⟨A,rfl⟩ := children A
    exact (tau_sum hp hq D A).summable
  · intro r bounds rad
    rw [tau_eq hp hq]
    refine (TreeCoefficients.entries le_rfl hp hq (fun n ↦ (bounds n).1) (fun n ↦ (bounds n).2) rad D A).congr ?_
    intro n
    rw [trees_alphabet]
    exact (table_eq le_rfl (TreeCoefficients.alphabet n) (r n) D A).symm

/-- The formula for τ_p. For 0 < p < 1/2 and all forests A, D the sum Z(A,D) converges, and
τ_p(•(D),•(A)) = p²/(1-p)² Z(A,D). -/
theorem formula_tauZ {p : ℝ} (hp : 0 < p) (hq : p < 1 / 2) (A D : Forest) :
    (Summable fun u : Marks A D ↦ p ^ (2 * size u.1)) ∧
      tau p (node D) (node A) = p ^ 2 / (1 - p) ^ 2 * sumZ p A D := by
  refine ⟨(sumZ_sum hp hq A D).summable,?_⟩
  rw [sumZ,(sumZ_sum hp hq A D).tsum_eq]
  exact (tau_sum hp hq D A).tsum_eq

end
end PaperLower

/-- info: 'PaperLower.lemma_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperLower.lemma_limit

/-- info: 'PaperLower.formula_tauZ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperLower.formula_tauZ
