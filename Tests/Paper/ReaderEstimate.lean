import Tests.Paper.Definitions

/-! # The first estimate for the reader

Section 1.2, the first inequality of (2). Every pair of a forest G and an allowed interleaving with F is a possible
text of the reader, and the reader survives it. So the weighted sum over all G is at most the probability that the
reader survives F. -/

open PaperUpper
noncomputable section
namespace Tests.Paper.ReaderEstimate

theorem x_pos : 0 < x := by norm_num [x]
theorem α_pos : 0 < α := by norm_num [α]
theorem α_lt_one : α < 1 := by norm_num [α]

/-- The prices of the codes are positive by (U1). -/
theorem prices (h : U1) : Charge.Prices (RootBinding.height H) :=
  fun _ hw ↦ Rat.cast_pos.mpr (h.2.1 _ hw)

theorem price_empty (h : U1) : RootBinding.height H [] = 1 := by
  change (H [] : ℝ) = 1
  rw [h.2.2.2.1,Rat.cast_one]

/-- The three lines of (U2) give the bracket tests of the library. The visible suffix starts with the opening bracket of
the oldest vertex that is still open. -/
theorem brackets (h1 : U1) (h2 : U2) : Charge.Tests b H wt y := by
  have scale : 0 < α * (1 - α) := mul_pos α_pos (sub_pos.mpr α_lt_one)
  refine ⟨div_pos x_pos scale,h1.2.2.1,fun i ↦ (h1.1 i).2.2,h2.1,?_,?_⟩
  · intro i he
    apply h2.2.1 i
    unfold Contour.suffix
    cases last : i.val.getLast? with
    | none => exact Nat.zero_le _
    | some w =>
      have hw := Charge.bounded i.property w (List.mem_of_getLast? last)
      have hn : Contour.size w ≠ 9 := by
        intro h
        simp [Charge.expire,last,h] at he
      change Contour.size (true :: w) ≤ 9
      simp only [Contour.size,List.count_cons_self] at hw hn ⊢
      omega
  · intro i u he
    rcases Charge.opening i.property (fun _ ↦ 0) with ⟨hn,_⟩ | ⟨a,w,eq,hw,exp,_⟩
    · rw [hn] at he
      contradiction
    rw [exp] at he
    have e := Option.some.inj he
    subst u
    have suff : Contour.suffix i.val = true :: w := by rw [eq]; simp [Contour.suffix]
    have n : Contour.size (Contour.suffix i.val) = 10 := by
      rw [suff,Contour.size,List.count_cons_self]
      change Contour.size w + 1 = 10
      rw [hw]
    have h := h2.2.2 i n
    rw [suff] at h
    exact h

/-- The sum over all pairs of a forest and an interleaving is at most the probability of survival. The library stores
the mirror image of F. -/
theorem mass_le (h1 : U1) (h2 : U2) (F : StanleyWilf.Forest) :
    Summable (Charge.mass α y H F.mirror) ∧
      ∑' z, Charge.mass α y H F.mirror z ≤ ReturnLaw.survive pkt.e b α F 7 (pkt.e Contour.start) := by
  have rows := brackets h1 h2
  have source := Bounds.sources pkt.e b α_pos α_lt_one.le F.mirror (pkt.e Contour.start) 7 (.inr rfl)
  rw [StanleyWilf.Forest.mirror_mirror] at source
  have le := Charge.fromTests pkt.e b α_pos α_lt_one.le rows (prices h1) (price_empty h1) F.mirror
  have sm := Summable.of_nonneg_of_le
    (Charge.massNonneg b α_pos α_lt_one.le rows (prices h1) F.mirror) le source.1
  exact ⟨sm,(sm.tsum_le_tsum le source.1).trans source.2⟩

/-- The mirror image, as a permutation of the plane forests. -/
def flip : StanleyWilf.Forest ≃ StanleyWilf.Forest :=
  ⟨StanleyWilf.Forest.mirror,StanleyWilf.Forest.mirror,
    StanleyWilf.Forest.mirror_mirror,StanleyWilf.Forest.mirror_mirror⟩

/-- One forest G contributes α^|F| x^|G| A(F,G) f(G) to the sum over the pairs. -/
theorem term_eq (F : StanleyWilf.Forest) (G : Output) :
    (A F G.val : ℝ) * Charge.term α y H F.mirror G.val.mirror =
      (α : ℝ)^RootCut.vertices F * summand α x H F G := by
  have scale : α * (1 - α) ≠ 0 := (mul_pos α_pos (sub_pos.mpr α_lt_one)).ne'
  have hxy : Walk.x α y = (x : ℝ) := by
    rw [WalkClient.exact_cast,y,mul_div_cancel₀ _ scale]
  have r := Walk.rescale α_pos y H G.val.mirror
  rw [hxy,Walk.normPrice,Walk.V,Charge.reflected,StanleyWilf.Forest.mirror_mirror] at r
  change (x : ℝ)^RootCut.vertices G.val * f α H G.val =
    ((1 - (α : ℝ)) * (y : ℝ))^RootCut.vertices G.val * V H G.val at r
  rw [Charge.term,Charge.reflected,Charge.reflected,StanleyWilf.Forest.mirror_mirror]
  change (A F G.val : ℝ) * ((α : ℝ)^RootCut.vertices F *
      (((1 - (α : ℝ)) * (y : ℝ))^RootCut.vertices G.val * V H G.val)) =
    (α : ℝ)^RootCut.vertices F * ((x : ℝ)^RootCut.vertices G.val * (A F G.val : ℝ) * f α H G.val)
  rw [← r]
  ring

/-- The empty forest contributes α^|F|. -/
theorem term_empty (F : StanleyWilf.Forest) :
    (A F .nil : ℝ) * Charge.term α y H F.mirror StanleyWilf.Forest.nil.mirror =
      (α : ℝ)^RootCut.vertices F := by
  change (Charge.multiplicity F.mirror .nil : ℝ) * Charge.term α y H F.mirror .nil = _
  rw [Charge.emptyUnique,Nat.cast_one,one_mul,Charge.emptyTerm,Charge.reflected]

/-- The sum over the pairs, collected by the forest G. -/
theorem collected {F : StanleyWilf.Forest} (sm : Summable (Charge.mass α y H F.mirror)) :
    Summable (summand α x H F) ∧
      (α : ℝ)^RootCut.vertices F * (1 + ∑' G : Output, summand α x H F G) =
        ∑' z, Charge.mass α y H F.mirror z := by
  let d := (α : ℝ)^RootCut.vertices F
  have hd : d ≠ 0 := (pow_pos (Rat.cast_pos.mpr α_pos) _).ne'
  let W := fun G : StanleyWilf.Forest ↦ (A F G : ℝ) * Charge.term α y H F.mirror G.mirror
  have all : HasSum W (∑' z, Charge.mass α y H F.mirror z) := flip.hasSum_iff.mpr (Charge.regroup sm)
  have single : HasSum (W ∘ (↑) : ({StanleyWilf.Forest.nil} : Set StanleyWilf.Forest) → ℝ) d := by
    have h := hasSum_singleton StanleyWilf.Forest.nil W
    rw [show W .nil = d from term_empty F] at h
    exact h
  have rest : HasSum (fun G : Output ↦ W G.val) (∑' z, Charge.mass α y H F.mirror z - d) :=
    (HasSum.hasSum_iff_compl (f := W) (s := {StanleyWilf.Forest.nil}) single).mp all
  have scaled : HasSum (fun G : Output ↦ d * summand α x H F G) (∑' z, Charge.mass α y H F.mirror z - d) :=
    rest.congr_fun fun G ↦ (term_eq F G).symm
  have s : Summable (summand α x H F) := (summable_mul_left_iff hd).mp scaled.summable
  refine ⟨s,?_⟩
  have e : d * ∑' G : Output, summand α x H F G = ∑' z, Charge.mass α y H F.mirror z - d := by
    rw [← tsum_mul_left]
    exact scaled.tsum_eq
  change d * (1 + ∑' G : Output, summand α x H F G) = _
  rw [mul_add,mul_one,e]
  ring

end Tests.Paper.ReaderEstimate

/-- The first estimate of (2): α^|F| (1 + (T_x f)(F)) ≤ S_F(7,∅) for every plane forest F, and the sum
(T_x f)(F) converges. Here `ReturnLaw.survive` is S_F, the probability that the reader survives F. -/
theorem PaperUpper.eq_sandwich_left : U1 → U2 → ∀ F : StanleyWilf.Forest,
    Summable (summand α x H F) ∧
      (α : ℝ)^RootCut.vertices F * (1 + ∑' G : Output, summand α x H F G) ≤
        ReturnLaw.survive pkt.e b α F 7 (pkt.e Contour.start) := by
  intro h1 h2 F
  obtain ⟨sm,le⟩ := Tests.Paper.ReaderEstimate.mass_le h1 h2 F
  obtain ⟨s,e⟩ := Tests.Paper.ReaderEstimate.collected sm
  exact ⟨s,e.trans_le le⟩

/-- info: 'PaperUpper.eq_sandwich_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperUpper.eq_sandwich_left

end
