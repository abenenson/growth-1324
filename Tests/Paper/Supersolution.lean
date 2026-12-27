import Tests.Paper.Definitions
import Growth1324.Upper.Layers.LayerCodes

/-! # Section 3.2, Lemma 6, a function with 1 + T_x f ≤ f bounds the growth -/

open PaperUpper

/-- Lemma 6 holds for all parameters and normalized positive prices satisfying the hypotheses
below and specializes to the printed data at `PaperUpper.α`, `PaperUpper.x` and `PaperUpper.H`. -/
theorem PaperUpper.lemma6 : ∀ (α x : ℚ) (H : Graph.Word → ℚ),
  0 < x → x < α → α < 1 → (∀ w ∈ Graph.codes, 0 < H w) → H [] = 1 →
(∀ F : StanleyWilf.Forest, ∃ s : ℝ, HasSum (summand α x H F) s ∧ 1 + s ≤ f α H F) →
  (∀ N : ℕ, (∑ i ∈ (Finset.range (N + 1)).erase 0, (Walk.I i : ℝ) * (x : ℝ) ^ i) ≤ (x : ℝ) / (α : ℝ)) ∧
  (∀ n : ℕ, (Growth1324.a n : ℝ) * (x : ℝ) ^ n ≤ (1 - (x : ℝ) / (α : ℝ))⁻¹) ∧
  Domino.stanleyWilf1324 ≤ 1 / (x : ℝ) := by
  intro α x H hx hxa _ hH hunit hsuper
  have hxR : 0 < (x : ℝ) := Rat.cast_pos.mpr hx
  have haR : 0 < (α : ℝ) := Rat.cast_pos.mpr (hx.trans hxa)
  have hp : Charge.Prices (RootBinding.height H) :=
    fun _ hw => Rat.cast_pos.mpr (hH _ hw)
  have hf (F : StanleyWilf.Forest) : 0 ≤ f α H F :=
    (div_pos (Charge.pricePos hp F) (pow_pos haR (RootCut.vertices F))).le
  have hterm (F : StanleyWilf.Forest) (G : Output) : 0 ≤ summand α x H F G := by
    unfold summand
    exact mul_nonneg (mul_nonneg (pow_nonneg hxR.le _) (Nat.cast_nonneg _)) (hf G.val)

  -- Walk stores the mirror of the forest used in (12).
  let v := fun F : StanleyWilf.Forest => f α H F.mirror
  have hleaf : v Walk.leaf = 1 / (α : ℝ) := by
    have hu : RootBinding.height H [] = 1 := by
      change (H [] : ℝ) = 1
      rw [hunit, Rat.cast_one]
    change RootStep.price (RootBinding.rate (RootBinding.height H)) Walk.leaf / (α : ℝ)^1 = _
    rw [Walk.leaf, (Charge.normalized hp hu).2.2, pow_one]

  -- Only the nonempty outputs occur in the sum. The unit stays outside the cutoff.
  have cutoff (N : ℕ) (F : StanleyWilf.Forest) :
      1 + Walk.op (x : ℝ) N v F ≤ v F := by
    obtain ⟨s, hs, hbound⟩ := hsuper F.mirror
    let toOutput : {G // G ∈ Walk.outputs N} → Output := fun G =>
      ⟨G.val.mirror, by
        have h : 0 < RootCut.vertices G.val.mirror := by
          rw [Charge.reflected]
          exact ((Walk.mem N G.val).mp G.property).1
        intro he
        rw [he] at h
        exact (lt_irrefl (0 : ℕ)) h⟩
    have hinj : Function.Injective toOutput := by
      intro G K he
      have h : G.val.mirror = K.val.mirror := congrArg Subtype.val he
      apply Subtype.ext
      simpa only [StanleyWilf.Forest.mirror_mirror] using congrArg StanleyWilf.Forest.mirror h
    have hsum := sum_le_hasSum ((Walk.outputs N).attach.image toOutput)
      (fun G _ => hterm F.mirror G) hs
    rw [Finset.sum_image hinj.injOn] at hsum
    refine le_trans (add_le_add le_rfl ?_) hbound
    refine le_trans (le_of_eq ?_) hsum
    rw [Walk.op, ← Finset.sum_attach]
    apply Finset.sum_congr rfl
    intro G _
    change (Charge.multiplicity F G.val : ℝ) *
        ((x : ℝ) ^ RootCut.vertices G.val * f α H G.val.mirror) =
      (x : ℝ) ^ RootCut.vertices G.val.mirror *
        (Charge.multiplicity F.mirror.mirror G.val.mirror.mirror : ℝ) * f α H G.val.mirror
    simp only [StanleyWilf.Forest.mirror_mirror, Charge.reflected]
    ac_rfl

  have iter (N m : ℕ) : Walk.total (x : ℝ) N m ≤ v := by
    induction m with
    | zero =>
      intro F
      have hv : 0 ≤ v := fun G => hf G.mirror
      exact (le_add_of_nonneg_right (Walk.op_nonneg hxR.le hv F)).trans (cutoff N F)
    | succ m ih =>
      intro F
      rw [Walk.total]
      exact (add_le_add le_rfl (Walk.op_mono hxR.le ih F)).trans (cutoff N F)
  have chains (N : ℕ) :
      (∑ l ∈ Walk.chains N N Walk.leaf, (x : ℝ) ^ Walk.lengthOf l) ≤ (x : ℝ) / (α : ℝ) := by
    simp only [Walk.lengthOf, pow_add, pow_one, ← Finset.mul_sum, Walk.chain_sum]
    have h := mul_le_mul_of_nonneg_left (iter N N Walk.leaf) hxR.le
    rw [hleaf, ← mul_div_assoc, mul_one] at h
    exact h

  -- The encoding preserves size both for a single summand and for a list of them.
  let E := Walk.encoding
  have pieces (N : ℕ) :
      (∑ i ∈ (Finset.range (N + 1)).erase 0, (Walk.I i : ℝ) * (x : ℝ) ^ i) ≤
        (x : ℝ) / (α : ℝ) := by
    let _ : ∀ i, Fintype (Walk.AtSize i) := fun _ => Fintype.ofFinite _
    let S := ((Finset.range (N + 1)).erase 0).sigma
      (fun i => (Finset.univ : Finset (Walk.AtSize i)))
    have sub : ∀ p ∈ S, E.code (Walk.pieceOf p) ∈ Walk.chains N N Walk.leaf := by
      intro p h
      have hi := (Finset.mem_erase.mp (Finset.mem_sigma.mp h).1).2
      exact Walk.in_chains E (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    have h := Walk.compare_sum (fun p => E.code (Walk.pieceOf p))
      (E.inj.comp Walk.pieceOf_inj) sub (fun l => (x : ℝ) ^ Walk.lengthOf l)
      (fun _ => pow_nonneg hxR.le _)
    refine le_trans (le_of_eq ?_) (h.trans (chains N))
    unfold S
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    simp_rw [E.size]
    change (Walk.I i : ℝ) * _ = ∑ _p : Walk.AtSize i, (x : ℝ) ^ i
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Walk.I, Nat.card_eq_fintype_card]

  let r := (x : ℝ) / (α : ℝ)
  let C := (1 - r)⁻¹
  have hr : 0 ≤ r := div_nonneg hxR.le haR.le
  have hr1 : r < 1 := (div_lt_one haR).mpr (Rat.cast_lt.mpr hxa)
  have hC : 0 < C := inv_pos.mpr (sub_pos.mpr hr1)
  have step : 1 + r * C = C := by
    have h : (1 - r) * C = 1 := mul_inv_cancel₀ (sub_pos.mpr hr1).ne'
    rw [sub_mul, one_mul] at h
    exact (sub_eq_iff_eq_add.mp h).symm
  have lists (N m : ℕ) :
      (∑ w ∈ Walk.words N m, (x : ℝ) ^ Walk.weight Walk.lengthOf w) ≤ C := by
    induction m with
    | zero =>
      simp only [Walk.words, Finset.sum_singleton, Walk.weight, List.map_nil, List.sum_nil, pow_zero]
      exact (le_add_of_nonneg_right (mul_nonneg hr hC.le)).trans_eq step
    | succ m ih =>
      rw [Walk.words, Walk.branch_sum, ← Finset.sum_mul]
      refine le_trans ?_ step.le
      exact add_le_add le_rfl (mul_le_mul (chains N) ih
        (Finset.sum_nonneg fun _ _ => pow_nonneg hxR.le _) hr)
  have counts (n : ℕ) : (StanleyWilf.count n : ℝ) * (x : ℝ) ^ n ≤ C := by
    let _ : Fintype (StanleyWilf.Av n) := Fintype.ofFinite _
    have h := Walk.compare_sum (s := Finset.univ) (Walk.encode E) (Walk.encode_inj E n)
      (fun p _ => Walk.encoded_mem E p) (fun w => (x : ℝ) ^ Walk.weight Walk.lengthOf w)
      (fun _ => pow_nonneg hxR.le _)
    simp_rw [Walk.encoded_size] at h
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card] at h
    exact h.trans (lists n n)
  refine ⟨pieces, ?_, ?_⟩
  · intro n
    rw [Growth1324.a_eq_count]
    exact counts n
  · have major (n : ℕ) : (StanleyWilf.count n : ℝ) ≤ C * (x : ℝ)⁻¹ ^ n := by
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hxR _)]
      exact counts n
    rw [one_div]
    apply le_of_not_gt
    intro h
    obtain ⟨L, lim, _, hlt⟩ := StanleyWilf.bound_of_majorant hC (inv_pos.mpr hxR) h major
    rw [← Growth1324.roots_eq, Growth1324.roots_eq_domino] at lim
    exact (ne_of_lt hlt) (tendsto_nhds_unique lim Domino.tendsto_ordinary)

/-- info: 'PaperUpper.lemma6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperUpper.lemma6
