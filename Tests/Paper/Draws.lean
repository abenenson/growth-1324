import Tests.Paper.Blocks
import Tests.Paper.ChargeFunction

/-! # The measures of the blocks and the draw of the marks, Section 4.3 and Section 4.5

The measure ν of a block, equation (30), and the random word of marks of one forest: the sums Σ_j,
the probabilities of the draws and of the stop, the charge Φ(ξ) and the weight ref(ξ). -/
namespace PaperLower
open Domino Domino.Motif Domino.Checker.Direct.Cuts
open Finset
noncomputable section

/-! The lists of the data stay closed, since their lengths would otherwise be computed. -/
attribute [local irreducible] Domino.Motif.Bind.Ticks.Real.ps Domino.Motif.Bind.Ticks.Full.sheet

/-! ### The measure of a block -/

instance (F : Forest) (I : GapInterval) : Decidable (Closed F I) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The block (a,b] of F is closed and nonempty, and its forest is the paid label of the row j. -/
def PaidAt (F : Forest) (a b : ℕ) (j : PaidRow) : Prop :=
  a < b ∧ Closed F ⟨a,b⟩ ∧ (row j).label = Context.code (between F ⟨a,b⟩)

open Classical in
/-- The measure on κ with the mass m at the point a, read at the point x. -/
def pointMass {κ : Type} (m : ℝ) (a x : κ) : ℝ := if x = a then m else 0

open Classical in
/-- ν_𝔟(𝔞) for the block 𝔟 = (a,b] of F, Section 4.3. A paid label has the mass m_𝔟 at its
representative. The empty block and each block of length one that is not paid have the mass B_∅ at
the empty representative. All others are given by equation (30). -/
def ν (F : Forest) (a b : ℕ) (𝔞 : Rep) : ℝ :=
  if h : ∃ j, PaidAt F a b j then
    pointMass (mass h.choose) (origin (some h.choose)) 𝔞
  else if _short : b ≤ a+1 then
    pointMass (B (origin none)) (origin none) 𝔞
  else ν F a (b-1) 𝔞 + η .nil * ν F a (b-1) 𝔞 +
    ∑ i ∈ ((Ioo a b).filter (fun i ↦ Closed F ⟨i,b⟩)).attach,
      η (between F ⟨i.1,b⟩) * ν F a i.1 𝔞
termination_by b
decreasing_by
  all_goals first
    | omega
    | exact (mem_Ioo.mp (mem_filter.mp i.2).1).2

/-- The empty block, and a block of length one that is not paid. -/
theorem ν_short (F : Forest) {a b : ℕ} (free : ¬∃ j, PaidAt F a b j) (short : b ≤ a+1)
    (𝔞 : Rep) : ν F a b 𝔞 = pointMass (B (origin none)) (origin none) 𝔞 := by
  rw [ν,dite_eq_right free,dite_eq_left short]

/-- **Equation (30)**, for every other block that is not paid. -/
theorem ν_step (F : Forest) {a b : ℕ} (free : ¬∃ j, PaidAt F a b j) (long : a+1 < b)
    (𝔞 : Rep) : ν F a b 𝔞 = ν F a (b-1) 𝔞 + η .nil * ν F a (b-1) 𝔞 +
      ∑ i ∈ (Ioo a b).filter (fun i ↦ Closed F ⟨i,b⟩), η (between F ⟨i,b⟩) * ν F a i 𝔞 := by
  rw [ν,dite_eq_right free,dite_eq_right (Nat.not_le.mpr long)]
  exact congrArg (_ + ·) (sum_attach _ (fun i ↦ η (between F ⟨i,b⟩) * ν F a i 𝔞))

/-! ### The draws at one gap -/

/-- Z_j = r₁(F)⋯r_j(F), equation (25). -/
def Z (F : Forest) (j : ℕ) : ℝ := ∏ i ∈ Icc 1 j, rate F i

/-- Z₀ = 1, Section 4.5. -/
theorem Z_zero (F : Forest) : Z F 0 = 1 := rfl

/-- Z_n = ρ⁺(F) for the last gap n, Section 4.5. -/
theorem Z_last (F : Forest) : Z F (nodes F) = rhoPlus F := (rhoPlus_eq F).symm

/-- The weight Z_i ν_{(i,j]}(𝔞) e^{φ(X_𝔞-s_j)} of the draw of the gap i and of 𝔞 at gap j. The
numbers s_j are given as the function s. -/
def drawWeight (F : Forest) (s : ℕ → ℝ) (j i : ℕ) (𝔞 : Rep) : ℝ :=
  Z F i * (ν F i j 𝔞 * Real.exp (φ (X 𝔞 - s j)))

/-- Σ_j, the right side of the inequality in Lemma 20, Section 4.5. -/
def drawTotal (F : Forest) (s : ℕ → ℝ) (j : ℕ) : ℝ :=
  2 * Rj F j + ∑ i ∈ range j, ∑ 𝔞, drawWeight F s j i 𝔞

/-- The two properties of the number s_j in Lemma 20, Section 4.5. -/
def IsSite (F : Forest) (s : ℕ → ℝ) (j : ℕ) : Prop :=
  s j ∈ Set.Icc (-0.7 : ℝ) 3.25 ∧
    ∑ i ∈ range j, ∑ 𝔞, drawWeight F s j i 𝔞 * ψ (X 𝔞 - s j) = 0 ∧ Z F j ≤ drawTotal F s j

/-- The probability 2R_j/Σ_j of the stop at gap j. -/
def stopProb (F : Forest) (s : ℕ → ℝ) (j : ℕ) : ℝ := 2 * Rj F j / drawTotal F s j

/-- The probability of the draw of the gap i < j and of the representative 𝔞 at gap j. -/
def drawProb (F : Forest) (s : ℕ → ℝ) (j i : ℕ) (𝔞 : Rep) : ℝ :=
  drawWeight F s j i 𝔞 / drawTotal F s j

/-! ### Words of marks -/

/-- A mark 𝔞_k together with the gap j_k at which its block begins. -/
abbrev Mark := ℕ × Rep

/-- The words that can be drawn from gap j on: j > j₁ > … > j_l. -/
def IsWord (j : ℕ) (ξ : List Mark) : Prop := (j :: ξ.map Prod.fst).IsChain (fun a b ↦ b < a)

section General
variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The words over any finite set κ in place of the representatives. -/
def wordsOver (κ : Type) [Fintype κ] [DecidableEq κ] (j : ℕ) : Finset (List (ℕ × κ)) :=
  insert [] ((range j).attach.biUnion fun i ↦
    univ.biUnion fun x : κ ↦ (wordsOver κ i.1).image ((i.1,x) :: ·))
termination_by j
decreasing_by exact mem_range.mp i.2

theorem mem_wordsOver {j : ℕ} {ξ : List (ℕ × κ)} :
    ξ ∈ wordsOver κ j ↔ (j :: ξ.map Prod.fst).IsChain (fun a b ↦ b < a) := by
  induction ξ generalizing j with
  | nil =>
    rw [wordsOver]
    exact ⟨fun _ ↦ List.IsChain.singleton _,fun _ ↦ mem_insert_self _ _⟩
  | cons a ξ ih =>
    obtain ⟨i,x⟩ := a
    rw [wordsOver,List.map_cons,List.isChain_cons_cons]
    constructor
    · intro h
      obtain ⟨⟨k,hk⟩,_,h⟩ :=
        mem_biUnion.mp ((mem_insert.mp h).resolve_left (List.cons_ne_nil _ _))
      obtain ⟨y,_,h⟩ := mem_biUnion.mp h
      obtain ⟨ζ,h,e⟩ := mem_image.mp h
      have e' : (k,y) :: ζ = (i,x) :: ξ := e
      cases e'
      exact ⟨mem_range.mp hk,ih.mp h⟩
    · rintro ⟨lt,h⟩
      refine mem_insert_of_mem (mem_biUnion.mpr ⟨⟨i,mem_range.mpr lt⟩,mem_attach _ _,?_⟩)
      exact mem_biUnion.mpr ⟨x,mem_univ _,mem_image.mpr ⟨ξ,ih.mpr h,rfl⟩⟩

theorem sum_wordsOver (j : ℕ) (f : List (ℕ × κ) → ℝ) : ∑ ξ ∈ wordsOver κ j, f ξ =
    f [] + ∑ i ∈ range j, ∑ x, ∑ ξ ∈ wordsOver κ i, f ((i,x) :: ξ) := by
  let put (x : Σ _ : ℕ, κ × List (ℕ × κ)) : List (ℕ × κ) := (x.1,x.2.1) :: x.2.2
  have e : wordsOver κ j = insert []
      (((range j).sigma fun i ↦ (univ : Finset κ) ×ˢ wordsOver κ i).image put) := by
    ext ξ
    rw [mem_wordsOver]
    cases ξ with
    | nil => exact ⟨fun _ ↦ mem_insert_self _ _,fun _ ↦ List.IsChain.singleton _⟩
    | cons a ξ =>
      obtain ⟨i,x⟩ := a
      rw [List.map_cons,List.isChain_cons_cons]
      constructor
      · rintro ⟨lt,h⟩
        exact mem_insert_of_mem (mem_image.mpr ⟨⟨i,x,ξ⟩,mem_sigma.mpr ⟨mem_range.mpr lt,
          mem_product.mpr ⟨mem_univ _,mem_wordsOver.mpr h⟩⟩,rfl⟩)
      · intro h
        obtain ⟨⟨k,y,ζ⟩,hx,e⟩ :=
          mem_image.mp ((mem_insert.mp h).resolve_left (List.cons_ne_nil _ _))
        obtain ⟨lt,hx⟩ := mem_sigma.mp hx
        have e' : (k,y) :: ζ = (i,x) :: ξ := e
        cases e'
        exact ⟨mem_range.mp lt,mem_wordsOver.mp (mem_product.mp hx).2⟩
  rw [e,sum_insert,sum_image,sum_sigma]
  · exact congrArg (f [] + ·) (sum_congr rfl fun i _ ↦ sum_product _ _ _)
  · rintro ⟨i,x,ξ⟩ _ ⟨k,y,ζ⟩ _ e
    have e' : (i,x) :: ξ = (k,y) :: ζ := e
    cases e'
    rfl
  · intro h
    obtain ⟨x,_,e⟩ := mem_image.mp h
    exact List.cons_ne_nil _ _ e

end General

/-- The finite set of all words that can be drawn from gap j on. -/
def words (j : ℕ) : Finset (List Mark) := wordsOver Rep j

theorem mem_words {j : ℕ} {ξ : List Mark} : ξ ∈ words j ↔ IsWord j ξ := mem_wordsOver

/-- A sum over all words, sorted by the first draw. -/
theorem sum_words (j : ℕ) (f : List Mark → ℝ) : ∑ ξ ∈ words j, f ξ =
    f [] + ∑ i ∈ range j, ∑ 𝔞, ∑ ξ ∈ words i, f ((i,𝔞) :: ξ) := sum_wordsOver j f

/-- The probability of the word ξ for the draws that begin at gap j: the product of the
probabilities of its draws and of the stop at the end. For a forest F take j = |F|. -/
def wordProb (F : Forest) (s : ℕ → ℝ) : ℕ → List Mark → ℝ
  | j, [] => stopProb F s j
  | j, (i,𝔞) :: ξ => drawProb F s j i 𝔞 * wordProb F s i ξ

/-- The total charge Φ(ξ), the sum of φ(X_{𝔞_k}-s_{j_{k-1}}) over the marks of ξ. -/
def Φ (s : ℕ → ℝ) : ℕ → List Mark → ℝ
  | _, [] => 0
  | j, (i,𝔞) :: ξ => φ (X 𝔞 - s j) + Φ s i ξ

/-- ref(ξ), the product of R_{j_l} and of all ν_{(j_k,j_{k-1}]}(𝔞_k). -/
def ref (F : Forest) : ℕ → List Mark → ℝ
  | j, [] => Rj F j
  | j, (i,𝔞) :: ξ => ν F i j 𝔞 * ref F i ξ

/-- info: 'PaperLower.ν_short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ν_short
/-- info: 'PaperLower.ν_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ν_step
/-- info: 'PaperLower.sum_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_words

end
end PaperLower
