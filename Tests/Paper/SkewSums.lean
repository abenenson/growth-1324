import Growth1324.Shared.Bridges
import Growth1324.Upper.Layers.LayerCodes

/-! # Avoiders as skew sums

Section 3.2, (10). An avoider of length n is determined by the list of its skew-indecomposable summands. There are at
most n of them, and each has a length between 1 and n. The generating function of these lists is a sum of powers. -/

open StanleyWilf
open scoped Classical
noncomputable section
namespace Tests.Paper.SkewSums

/-- The length of a skew-indecomposable avoider. -/
def size (p : Walk.Piece) : ℕ := p.val.1

/-- All skew-indecomposable avoiders of length i. -/
def atSize (i : ℕ) : Finset (Walk.AtSize i) := @Finset.univ _ (Fintype.ofFinite _)

/-- `Walk.I i` is the number I_i of the paper. -/
theorem atSize_card (i : ℕ) : (atSize i).card = Walk.I i := by
  let _ : Fintype (Walk.AtSize i) := Fintype.ofFinite _
  rw [Walk.I,Nat.card_eq_fintype_card]
  rfl

/-- All skew-indecomposable avoiders with a length between 1 and n. -/
def pieces (n : ℕ) : Finset Walk.Piece := ((Finset.Icc 1 n).sigma atSize).image Walk.pieceOf

theorem mem_pieces {n : ℕ} {p : Walk.Piece} (h : size p ≤ n) : p ∈ pieces n := by
  have r : p.val.1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨p.property.1,h⟩
  have m : (⟨p.val.2,p.property⟩ : Walk.AtSize p.val.1) ∈ atSize p.val.1 :=
    @Finset.mem_univ _ (Fintype.ofFinite _) _
  exact Finset.mem_image.mpr ⟨⟨p.val.1,⟨p.val.2,p.property⟩⟩,Finset.mem_sigma.mpr ⟨r,m⟩,rfl⟩

theorem size_le {n : ℕ} {p : Walk.Piece} (h : p ∈ pieces n) : size p ≤ n := by
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
  exact (Finset.mem_Icc.mp (Finset.mem_sigma.mp hq).1).2

/-- The inner sum of (10), which is also the left side of (11). -/
theorem pieces_sum (t : ℝ) (n : ℕ) :
    ∑ p ∈ pieces n, t^size p = ∑ i ∈ Finset.Icc 1 n, (Walk.I i : ℝ) * t^i := by
  rw [pieces,Finset.sum_image Walk.pieceOf_inj.injOn,Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  change ∑ _p ∈ atSize i, t^i = _
  rw [Finset.sum_const,atSize_card,nsmul_eq_mul]

/-- The lists of at most m summands with lengths between 1 and n. -/
def lists (n : ℕ) : ℕ → Finset (List Walk.Piece)
  | 0 => {[]}
  | m+1 => Walk.branch (pieces n) fun _ ↦ lists n m

/-- Every summand has positive length, so there are at most as many summands as points. -/
theorem length_le (l : List Walk.Piece) : l.length ≤ (Walk.assemble l).1 := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    have pos : 0 < a.val.1 := a.property.1
    change l.length + 1 ≤ a.val.1 + (Walk.assemble l).1
    omega

theorem mem_lists {n m : ℕ} (l : List Walk.Piece) (hn : (Walk.assemble l).1 ≤ n) (hm : l.length ≤ m) :
    l ∈ lists n m := by
  induction l generalizing m with
  | nil => cases m <;> simp [lists,Walk.branch]
  | cons a l ih =>
    change a.val.1 + (Walk.assemble l).1 ≤ n at hn
    change l.length + 1 ≤ m at hm
    cases m with
    | zero => omega
    | succ m =>
      rw [lists,Walk.branch_mem]
      exact ⟨mem_pieces (show a.val.1 ≤ n by omega),ih (by omega) (by omega)⟩

/-- The lists of k summands contribute the k-th power. -/
theorem lists_sum (t : ℝ) (n m : ℕ) :
    ∑ l ∈ lists n m, t^Walk.weight size l = ∑ k ∈ Finset.range (m+1), (∑ p ∈ pieces n, t^size p)^k := by
  induction m with
  | zero => simp [lists,Walk.weight]
  | succ m ih =>
    rw [lists,Walk.branch_sum,← Finset.sum_mul,ih,Finset.sum_range_succ' _ (m+1)]
    simp only [pow_succ',pow_zero,← Finset.mul_sum]
    exact add_comm _ _

end Tests.Paper.SkewSums

open Tests.Paper.SkewSums

/-- (10), (eq:indec): a_n tⁿ ≤ Σ_{k=0}^n (Σ_{i=1}^n I_i tⁱ)^k for n ≥ 0 and t ≥ 0. -/
theorem PaperUpper.eq_indec (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (Growth1324.a n : ℝ) * t^n ≤
      ∑ k ∈ Finset.range (n+1), (∑ i ∈ Finset.Icc 1 n, (Walk.I i : ℝ) * t^i)^k := by
  let _ : Fintype (Av n) := Fintype.ofFinite _
  let split : Av n → List Walk.Piece := fun p ↦ Walk.factor ⟨n,p⟩
  have inj : Function.Injective split := by
    intro p q h
    have e : (⟨n,p⟩ : Walk.Block) = ⟨n,q⟩ := Walk.factor_inj h
    exact eq_of_heq (Sigma.mk.inj e).2
  have whole (p : Av n) : (Walk.assemble (split p)).1 = n :=
    congrArg Sigma.fst (Classical.choose_spec (Walk.factors ⟨n,p⟩))
  have bound := Walk.compare_sum (s := Finset.univ) (t := lists n n) split inj
    (fun p _ ↦ mem_lists (split p) (whole p).le ((length_le _).trans (whole p).le))
    (fun l ↦ t^Walk.weight size l) (fun _ ↦ pow_nonneg ht _)
  have each (p : Av n) : t^Walk.weight size (split p) = t^n := by
    have e : Walk.weight size (split p) = n := (Walk.assembled_size (split p)).trans (whole p)
    rw [e]
  have count : ∑ p : Av n, t^Walk.weight size (split p) = (Growth1324.a n : ℝ) * t^n := by
    rw [Finset.sum_congr rfl fun p _ ↦ each p,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      Growth1324.a_eq_count,StanleyWilf.count,Nat.card_eq_fintype_card]
  rw [← count,← pieces_sum,← lists_sum]
  exact bound

/-- info: 'PaperUpper.eq_indec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperUpper.eq_indec

end
