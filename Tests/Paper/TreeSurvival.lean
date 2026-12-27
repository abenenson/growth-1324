import Tests.Paper.ReaderEstimate
import Tests.Paper.Survival
import Tests.Paper.VertexPrices

/-! # Survival between the weighted sum and the price

Section 1.2, (2). Section 3.3, (13). Section 3.4, (17) and (18). -/

namespace PaperUpper
open RootCut Tests.Paper.ReaderEstimate
noncomputable section

/-- (2), (eq:sandwich): α^|F| (1 + (T_x f)(F)) ≤ S_F(7,∅) ≤ V(F) for every plane forest F, and the sum (T_x f)(F)
converges. Here `ReturnLaw.survive` is S_F, the probability that the reader survives F. -/
theorem eq_sandwich (h₁ : U1) (h₂ : U2) (h₃ : U3) (F : StanleyWilf.Forest) :
    Summable (summand α x H F) ∧
      (α : ℝ)^vertices F * (1 + ∑' G : Output, summand α x H F G) ≤
        ReturnLaw.survive pkt.e b α F 7 (pkt.e Contour.start) ∧
      ReturnLaw.survive pkt.e b α F 7 (pkt.e Contour.start) ≤ V H F := by
  obtain ⟨sm,le⟩ := eq_sandwich_left h₁ h₂ F
  exact ⟨sm,le,lemma10 h₁ h₃ F 7 _⟩

/-- (13), (eq:reader): the sum of α^|F| (x/α)^|G| A(F,G) V(G) over all plane forests G converges and is at most V(F).
The sum contains the term G = ∅. -/
theorem eq_reader (h₁ : U1) (h₂ : U2) (h₃ : U3) (F : StanleyWilf.Forest) :
    Summable (fun G : StanleyWilf.Forest ↦
      (α : ℝ)^vertices F * ((x : ℝ)/α)^vertices G * (A F G : ℝ) * V H G) ∧
    ∑' G : StanleyWilf.Forest,
      (α : ℝ)^vertices F * ((x : ℝ)/α)^vertices G * (A F G : ℝ) * V H G ≤ V H F := by
  obtain ⟨sm,lo,hi⟩ := eq_sandwich h₁ h₂ h₃ F
  let d := (α : ℝ)^vertices F
  let W := fun G : StanleyWilf.Forest ↦ (α : ℝ)^vertices F * ((x : ℝ)/α)^vertices G * (A F G : ℝ) * V H G
  have empty : W .nil = d := by
    have a : A F .nil = 1 := Charge.emptyUnique F.mirror
    change (α : ℝ)^vertices F * ((x : ℝ)/α)^0 * (A F .nil : ℝ) * 1 = (α : ℝ)^vertices F
    rw [a,pow_zero,Nat.cast_one,mul_one,mul_one,mul_one]
  have term (G : Output) : W G.val = d * summand α x H F G := by
    change (α : ℝ)^vertices F * ((x : ℝ)/α)^vertices G.val * (A F G.val : ℝ) * V H G.val =
      (α : ℝ)^vertices F * ((x : ℝ)^vertices G.val * (A F G.val : ℝ) * (V H G.val / (α : ℝ)^vertices G.val))
    rw [div_pow]
    ring
  have single : HasSum (W ∘ (↑) : ({StanleyWilf.Forest.nil} : Set StanleyWilf.Forest) → ℝ) d := by
    have h := hasSum_singleton StanleyWilf.Forest.nil W
    rw [empty] at h
    exact h
  have rest : HasSum (fun G : Output ↦ W G.val) (d * ∑' G : Output, summand α x H F G) :=
    (sm.hasSum.mul_left d).congr_fun term
  have all : HasSum W (d + d * ∑' G : Output, summand α x H F G) := by
    refine (HasSum.hasSum_iff_compl (f := W) (s := {StanleyWilf.Forest.nil}) single).mpr ?_
    rw [add_sub_cancel_left]
    exact rest
  have e : d + d * ∑' G : Output, summand α x H F G = d * (1 + ∑' G : Output, summand α x H F G) := by ring
  exact ⟨all.summable,(all.tsum_eq.trans e).trans_le (lo.trans hi)⟩

/-- (17), (eq:treebound): S_{•C}(r,i) ≤ S_{•C}(7,i) = Γ₇[S_C(0,·)](i) for every record r and every site i. By definition
`Bounds.prepended` is the right side, where Γ₇ reads a gap that starts with the record 7. -/
theorem eq_treebound (C : StanleyWilf.Forest) (r : Fin 8) (i : Fin pkt.n) :
    ReturnLaw.survive pkt.e b α (tree C) r i ≤ ReturnLaw.survive pkt.e b α (tree C) 7 i ∧
      ReturnLaw.survive pkt.e b α (tree C) 7 i = Bounds.prepended pkt.e b α C i := by
  have e : ReturnLaw.survive pkt.e b α (tree C) 7 i = Bounds.prepended pkt.e b α C i :=
    ReturnLaw.freeTree pkt.e b α_pos α_lt_one.le C (fun _ ↦ 1) i
  have le := Bounds.later pkt.e b α_pos α_lt_one.le C .nil (T := 1) zero_le_one (fun _ ↦ le_rfl) (r,i)
  rw [one_mul] at le
  exact ⟨le.trans_eq e.symm,e⟩

/-- (18), (eq:two): under (U1) and (U3), S_C(0,i) ≤ V(•C)/H(C) · D_C(i) and Γ₇[S_C(0,·)](i) ≤ V(•C) for every plane
forest C and every site i. -/
theorem eq_two (h₁ : U1) (h₃ : U3) (C : StanleyWilf.Forest) (i : Fin pkt.n) :
    ReturnLaw.survive pkt.e b α C 0 i ≤ V H (tree C) / HF C * D (key C) i ∧
      Bounds.prepended pkt.e b α C i ≤ V H (tree C) := by
  have keyPos := Charge.goodKey (prices h₁)
  have both := RootStep.simultaneous _ _ pkt.e b α_pos α_lt_one.le D X
    (RootBinding.ratePos _ keyPos) keyPos (RootBinding.priceShort _ keyPos) (RootBinding.priceLong _ keyPos)
    h₃.1 h₃.2.1 h₃.2.2.1 h₃.2.2.2 C
  have lone : V H (tree C) = RootStep.cost (RootBinding.rate (RootBinding.height H)) C := by
    simp only [V,tree,RootStep.price,RootStep.cost,mul_one]
  rw [lone]
  exact ⟨both.1 i,both.2 i⟩

/-- info: 'PaperUpper.eq_sandwich' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_sandwich
/-- info: 'PaperUpper.eq_reader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_reader
/-- info: 'PaperUpper.eq_treebound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_treebound
/-- info: 'PaperUpper.eq_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_two

end
end PaperUpper
