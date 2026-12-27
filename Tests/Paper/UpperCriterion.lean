import Tests.Paper.Definitions
import Tests.Paper.Supersolution

/-! # Section 3.1, Proposition 4, the upper bound from the conditions -/

open PaperUpper

/-- Proposition 4 derives the infinite and finite bounds and the growth estimate from (U1)–(U3). -/
theorem PaperUpper.proposition4 : U1 → U2 → U3 →
  (∀ F : StanleyWilf.Forest,
    Summable (summand α x H F) ∧
    1 + (∑' G : Output, summand α x H F G) ≤ f α H F ∧
    ∀ S : Finset Output, 1 + (∑ G ∈ S, summand α x H F G) ≤ f α H F) ∧
  (∀ n : ℕ, (Growth1324.a n : ℝ) * (x : ℝ) ^ n ≤ 1 / (1 - (x : ℝ) / (α : ℝ))) ∧
  Domino.stanleyWilf1324 ≤ 1 / (x : ℝ) := by
  intro h1 h2 h3
  have hx : 0 < x := by norm_num [x]
  have hxa : x < α := by norm_num [x, α]
  have ha := hx.trans hxa
  have hb : α < 1 := by norm_num [α]
  have hscale : 0 < α * (1 - α) := mul_pos ha (sub_pos.mpr hb)
  have hxy : Walk.x α y = (x : ℝ) := by
    rw [WalkClient.exact_cast, y, mul_div_cancel₀ _ hscale.ne']
  have hp : Charge.Prices (RootBinding.height H) :=
    fun _ hw => Rat.cast_pos.mpr (h1.2.1 _ hw)
  have hu : RootBinding.height H [] = 1 := by
    change (H [] : ℝ) = 1
    rw [h1.2.2.2.1, Rat.cast_one]

  -- The visible suffix starts with the opening of the oldest retained frame.
  -- Expiration adds the new opening to the word after that first bracket.
  have rows : Charge.Tests b H wt y := by
    refine ⟨div_pos hx hscale, h1.2.2.1, fun i => (h1.1 i).2.2, h2.1, ?_, ?_⟩
    · intro i he
      apply h2.2.1 i
      unfold Contour.suffix
      cases last : i.val.getLast? with
      | none => exact Nat.zero_le _
      | some w =>
        have hw := Charge.bounded i.property w (List.mem_of_getLast? last)
        have hn : Contour.size w ≠ 9 := by
          intro h
          simp [Charge.expire, last, h] at he
        change Contour.size (true :: w) ≤ 9
        simp only [Contour.size, List.count_cons_self] at hw hn ⊢
        omega
    · intro i u he
      rcases Charge.opening i.property (fun _ => 0) with
        ⟨hn, _⟩ | ⟨a, w, eq, hw, exp, _⟩
      · rw [hn] at he
        contradiction
      rw [exp] at he
      have e := Option.some.inj he
      subst u
      have suff : Contour.suffix i.val = true :: w := by rw [eq]; simp [Contour.suffix]
      have n : Contour.size (Contour.suffix i.val) = 10 := by
        rw [suff, Contour.size, List.count_cons_self]
        change Contour.size w + 1 = 10
        rw [hw]
      have h := h2.2.2 i n
      rw [suff] at h
      exact h

  -- Bound the source probabilities by survival, then apply the four parts of (U3).
  have keyPos := Charge.goodKey hp
  have free (G : StanleyWilf.Forest) :=
    (RootStep.simultaneous _ _ pkt.e b ha hb.le D X
      (RootBinding.ratePos _ keyPos) keyPos
      (RootBinding.priceShort _ keyPos) (RootBinding.priceLong _ keyPos)
      h3.1 h3.2.1 h3.2.2.1 h3.2.2.2 G).2
  have weighted (F : StanleyWilf.Forest) :
      Summable (Charge.mass α y H F) ∧ (∑' z, Charge.mass α y H F z) ≤ V H F.mirror := by
    let i := pkt.e Contour.start
    obtain ⟨hs, hsle⟩ := Bounds.sources pkt.e b ha hb.le F i 7 (.inr rfl)
    have le := Charge.fromTests pkt.e b ha hb.le rows hp hu F
    have sm := Summable.of_nonneg_of_le (Charge.massNonneg b ha hb.le rows hp F) le hs
    exact ⟨sm, (sm.tsum_le_tsum le hs).trans (hsle.trans
      (RootStep.outer _ pkt.e b ha hb.le (RootBinding.ratePos _ keyPos) free F.mirror (7, i)))⟩

  -- Regroup by the second forest, undo the storage mirror, and remove the input factor.
  let flip : StanleyWilf.Forest ≃ StanleyWilf.Forest :=
    ⟨StanleyWilf.Forest.mirror, StanleyWilf.Forest.mirror,
      StanleyWilf.Forest.mirror_mirror, StanleyWilf.Forest.mirror_mirror⟩
  have bound (F : StanleyWilf.Forest) :
      Summable (summand α x H F) ∧ 1 + (∑' G : Output, summand α x H F G) ≤ f α H F := by
    obtain ⟨sm, le⟩ := weighted F.mirror
    rw [StanleyWilf.Forest.mirror_mirror] at le
    let d := (α : ℝ) ^ RootCut.vertices F
    have hd : 0 < d := pow_pos (Rat.cast_pos.mpr ha) _
    let M := ∑' z, Charge.mass α y H F.mirror z
    let W := fun G : StanleyWilf.Forest =>
      (A F G : ℝ) * Charge.term α y H F.mirror G.mirror / d
    have all : HasSum W (M / d) :=
      (flip.hasSum_iff.mpr (Charge.regroup sm)).div_const d
    have empty : W .nil = 1 := by
      change (Charge.multiplicity F.mirror .nil : ℝ) * Charge.term α y H F.mirror .nil / d = 1
      rw [Charge.emptyUnique, Nat.cast_one, one_mul, Charge.emptyTerm, Charge.reflected]
      exact div_self hd.ne'
    have single : HasSum (W ∘ (↑) : ({StanleyWilf.Forest.nil} : Set StanleyWilf.Forest) → ℝ) 1 := by
      have h := hasSum_singleton StanleyWilf.Forest.nil W
      rw [empty] at h
      exact h
    have rest : HasSum (fun G : Output => W G.val) (M / d - 1) :=
      (HasSum.hasSum_iff_compl (f := W) (s := {StanleyWilf.Forest.nil}) single).mp all
    have hs : HasSum (summand α x H F) (M / d - 1) := by
      refine rest.congr_fun ?_
      intro G
      have scale := Walk.rescale ha y H G.val.mirror
      rw [hxy, Walk.normPrice, Walk.V, Charge.reflected, StanleyWilf.Forest.mirror_mirror] at scale
      change (x : ℝ) ^ RootCut.vertices G.val * f α H G.val =
        ((1 - (α : ℝ)) * (y : ℝ)) ^ RootCut.vertices G.val * V H G.val at scale
      unfold summand W
      rw [Charge.term, Charge.reflected, Charge.reflected, StanleyWilf.Forest.mirror_mirror]
      change (x : ℝ) ^ RootCut.vertices G.val * (A F G.val : ℝ) * f α H G.val =
        (A F G.val : ℝ) * (d * (((1 - (α : ℝ)) * (y : ℝ)) ^ RootCut.vertices G.val * V H G.val)) / d
      rw [← scale, mul_left_comm (A F G.val : ℝ) d, mul_div_cancel_left₀ _ hd.ne']
      ac_rfl
    refine ⟨hs.summable, ?_⟩
    rw [hs.tsum_eq, add_comm, sub_add_cancel]
    exact div_le_div_of_nonneg_right le hd.le

  have sup (F : StanleyWilf.Forest) :
      ∃ s : ℝ, HasSum (summand α x H F) s ∧ 1 + s ≤ f α H F :=
    ⟨_, (bound F).1.hasSum, (bound F).2⟩
  have ends := PaperUpper.lemma6 α x H hx hxa hb h1.2.1 h1.2.2.2.1 sup
  refine ⟨?_, ?_, ends.2.2⟩
  · intro F
    obtain ⟨sm, le⟩ := bound F
    refine ⟨sm, le, ?_⟩
    intro S
    refine le_trans (add_le_add le_rfl (sm.sum_le_tsum S ?_)) le
    intro G _
    unfold summand
    exact mul_nonneg
      (mul_nonneg (pow_nonneg (Rat.cast_pos.mpr hx).le _) (Nat.cast_nonneg _))
      (div_nonneg (Charge.pricePos hp G.val).le (pow_nonneg (Rat.cast_pos.mpr ha).le _))
  · intro n
    rw [one_div]
    exact ends.2.1 n

/-- info: 'PaperUpper.proposition4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperUpper.proposition4
