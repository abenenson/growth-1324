module

public import Growth1324.Lower.Analytic.Endpoint.EndpointSums

/-! # Cancellation identities at fixed markers at the turn -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section


variable {A B : ℝ → Six} {T Y : ℝ → ℝ} {s w D : ℝ}

theorem LeftSix.cat (a : LeftSix w A) (b : LeftSix w B) :
    LeftSix w (fun x ↦ (A x).cat (B x)) := by
  have k : Continuous (fun z : Packed × Packed ↦ pack ((unpack z.1).cat (unpack z.2))) := by
    dsimp only [pack,Six.cat,unpack]
    fun_prop
  exact k.continuousAt.comp_continuousWithinAt (ContinuousWithinAt.prodMk a b)

theorem LeftSix.plus (a : LeftSix w A) (b : LeftSix w B) :
    LeftSix w (fun x ↦ (A x).plus (B x)) := by
  exact ContinuousWithinAt.add a b

theorem LeftSix.scale (a : LeftSix w A) (b : ContinuousWithinAt T (Iio w) w) :
    LeftSix w (fun x ↦ (A x).scale (T x)) := by
  exact b.smul a

theorem LeftSix.val (a : LeftSix w A) :
    ContinuousWithinAt (fun x ↦ (A x).val) (Iio w) w := by
  exact (ContinuousWithinAt.fst a).snd.snd

theorem LeftSix.linear (a : LeftSix w A) (b : ContinuousWithinAt T (Iio w) w) (s : ℝ) :
    ContinuousWithinAt (fun x ↦ chosen.J s (T x) (A x)) (Iio w) w := by
  have k : Continuous (fun z : ℝ × Packed ↦ chosen.J s z.1 (unpack z.2)) := by
    dsimp only [J,dl,dt,dll,unpack]
    fun_prop
  exact k.continuousAt.comp_continuousWithinAt (b.prodMk a)

theorem left_sum {ι : Type} {I : Finset ι} {V : ℝ → ι → Six}
    (h : ∀ i ∈ I, LeftSix w (fun x ↦ V x i)) :
    LeftSix w (fun x ↦ sumSix I (V x)) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [sumSix,Finset.sum_empty]
    exact continuousWithinAt_const
  | @insert i I hi ih =>
    simp only [sumSix,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).plus
      (ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj)))

theorem LeftSix.eq (a : LeftSix w A) (b : LeftSix w B)
    (e : ∀ᶠ x in 𝓝[<] w, A x = B x) : A w = B w := by
  have k := tendsto_nhds_unique (ContinuousWithinAt.tendsto a)
    ((ContinuousWithinAt.tendsto b).congr' (e.mono fun _ z ↦ congrArg pack z.symm))
  exact congrArg unpack k

theorem label_bound (k : Option ℕ) (c : Bool) (u a : Forest) :
    |labelObs k c u a| ≤ cutCount a := by
  cases k with
  | none =>
    change |uEvent c u a| ≤ _
    rw [abs_of_nonneg (u_range c u a).1]
    exact (u_range c u a).2.trans (cutCount_one a)
  | some d =>
    change |vEvent c u d a| ≤ _
    rw [abs_of_nonneg (v_range c u d a).1]
    exact (v_range c u d a).2

theorem Turn.leftA (h : Turn T Y w D) (o : OffSite w (T w) (Y w)) (hs : s ∈ Icc 0 w)
    (k : Option ℕ) (c : Bool) (u : Forest) :
    LeftSix w (fun x ↦ stateA k c u s (T x)) := by
  exact h.fixed_six o le_rfl (label_bound k c u) s hs

theorem Turn.leftW (h : Turn T Y w D) (o : OffSite w (T w) (Y w)) (hs : s ∈ Icc 0 w)
    (k : Option ℕ) (c : Bool) (u : Forest) :
    LeftSix w (fun x ↦ stateW k c u s (T x)) := by
  exact h.fixed_six o blue_sub (label_bound k c u) s hs

theorem Turn.leftK (h : Turn T Y w D) (o : OffSite w (T w) (Y w)) (hs : s ∈ Icc 0 w)
    (k : Option ℕ) (c : Bool) (u : Forest) :
    LeftSix w (fun x ↦ stateK k c u s (T x)) := by
  refine h.fixed_six o blue_sub (G := priced (labelObs k c u)) ?_ s hs
  intro a
  rw [priced,blue,abs_mul,abs_of_pos (positive _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (price_range _).2).trans (label_bound _ _ _ _)

theorem Turn.left_shapes (h : Turn T Y w D) (hs : s ≤ 1) (p : Weights) :
    LeftSix w (fun x ↦ pureSix s (T x)) ∧ LeftSix w (fun x ↦ lastLocal p s (T x)) ∧
      LeftSix w (fun x ↦ wholeLocal p s (T x)) := by
  have t : ContDiffAt ℝ 3 id (T w) := contDiffAt_id
  have m : ContDiffAt ℝ 2 id (T w) := contDiffAt_id
  have j := pure_smooth (s := fun _ ↦ s) contDiffAt_const t hs h.size_pos.le h.upper
  have a := smooth_unit.restore m (j.of_le (by norm_num))
  have b := a.scale m
  have c := b.restore m (m.mul (cut_smooth (s := fun _ ↦ s)
    contDiffAt_const t hs h.size_pos.le h.upper))
  have d := ((a.cat b).scale (contDiffAt_const (c := chosen.y))).withStart m 0
  have l : SmoothSix (T w) (fun y ↦ lastLocal p s y) :=
    (((smooth_unit.scale contDiffAt_const).plus (b.scale contDiffAt_const)).plus
      (d.scale contDiffAt_const)).plus ((c.scale m).scale contDiffAt_const)
  have u : SmoothSix (T w) (fun y ↦ wholeLocal p s y) :=
    (a.cat ((smooth_unit.scale contDiffAt_const).plus (b.scale contDiffAt_const))).plus
      (c.cat (smooth_unit.scale contDiffAt_const))
  have r {A : ℝ → Six} (k : SmoothSix (T w) A) :
      LeftSix w (fun x ↦ A (T x)) :=
    k.pack.continuousAt.comp_continuousWithinAt h.flat.continuousWithinAt
  exact ⟨r a,r l,r u⟩

theorem Turn.left_feedback (h : Turn T Y w D) (hs : s ≤ 1) (k : Option ℕ) :
    LeftSix w (fun x ↦ feedbackBlock k s (T x)) := by
  cases k with
  | none => exact (h.left_shapes hs chosen).1.scale h.flat.continuousWithinAt
  | some _ => exact continuousWithinAt_const

theorem Turn.left_source (h : Turn T Y w D) (o : OffSite w (T w) (Y w)) (hs : s ∈ Icc 0 w)
    (k : Option ℕ) (a c : Forest) :
    LeftSix w (fun x ↦ sourceVector k a c s (T x)) := by
  have t := h.flat.continuousWithinAt
  have l (p : Weights) := h.left_shapes (hs.2.trans h.small) p
  have v : LeftSix w (fun x ↦ knownVector k a c s (T x)) := by
    have r := (h.leftA o hs k false a).cat (l (lastPrices (uEvent false c))).2.1
    have q := (l (wholePrices (labelObs k true (node c a)))).2.2
    refine (r.plus (left_sum ?_)).plus q
    intro p _
    exact (h.leftA o hs k false p.2).cat (l (lastPrices (uEvent true p.1))).2.1
  have m := h.leftW o hs k false (node c a)
  have b := (h.left_feedback (hs.2.trans h.small) k).cat (v.scale t)
  refine (m.plus ((left_sum ?_).scale t)).plus b
  intro p _
  exact (h.leftA o hs k false p.2).cat (h.leftK o hs none true p.1)
/-- At an off-site turn, the promoted transfer equation still holds at the endpoint size for each interior marker. -/
theorem Turn.end_transfer (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Ioo 0 w) (k : Option ℕ) (a c : Forest) :
    stateW k true (node c a) s (T w) =
      transfer ((six blueCount chosen.blue s (T w)).scale (T w)) (feedbackBlock k s (T w))
        ((lastSix s (T w)).scale (T w)) (sourceVector k a c s (T w))
        (stateA k true (node c a) s (T w)) (stateW k true (node c a) s (T w)) := by
  have t := h.flat.continuousWithinAt
  have l : s ∈ Icc 0 w := ⟨hs.1.le,hs.2.le⟩
  have r := h.left_feedback (hs.2.le.trans h.small) k
  have z := (h.left_shapes (hs.2.le.trans h.small) chosen).2.1.scale t
  have q := h.fixed_six o blue_sub (G := chosen.blue) (fun c ↦ by
    rw [blue,abs_of_pos (positive _)]
    exact (price_range _).2.trans (cutCount_one _)) s l
  have j := h.leftA o l k true (node c a)
  have u := h.leftW o l k true (node c a)
  have p := r.cat ((u.scale (continuousWithinAt_const (b := chosen.x))).plus (j.cat z))
  refine u.eq (((h.left_source o l k a c).plus (j.cat (q.scale t))).plus p) ?_
  filter_upwards [h.near,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hs.2)] with x hx le
  exact h.regular.transfer_eq hx.1 hs.1 (show s < x from le).le (hs.2.le.trans h.small) hx.2.1 k a c
/-- At an off-site turn, both label types satisfy the red equations at the endpoint size for every interior marker. -/
theorem Turn.end_red (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Ioo 0 w) (k : Option ℕ) (c : Bool) (u : Forest) :
    RedLaw s (T w) (stateA k c u s (T w)) (stateW k c u s (T w)) (anchored k c u (T w)) := by
  have t := h.flat.continuousWithinAt
  have l : s ∈ Icc 0 w := ⟨hs.1.le,hs.2.le⟩
  have a := h.leftA o l k c u
  have b := h.leftW o l k c u
  have e : ∀ᶠ x in 𝓝[<] w, RedLaw s (T x) (stateA k c u s (T x))
      (stateW k c u s (T x)) (anchored k c u (T x)) := by
    filter_upwards [h.near,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hs.2)] with x hx le
    rw [← h.regular.anchor_eq hx.1]
    exact h.regular.red (label_weight _ _ _) hx.1 hs.1 (show s < x from le).le
  have g : Continuous (fun z : ℝ × ℝ × Packed ↦
      pack (restore z.1 z.2.1 (unpack z.2.2))) := by
    dsimp only [pack,restore,unpack]
    fun_prop
  have v : LeftSix w (fun x ↦ restore (T x) (stateA k c u s (T x)).val (stateW k c u s (T x))) :=
    g.continuousAt.comp_continuousWithinAt (t.prodMk (a.val.prodMk b))
  have r := a.eq v (e.mono fun _ y ↦ y.restore_eq)
  have m : ContinuousWithinAt (fun x ↦ chosen.cs s (T x)) (Iio w) w :=
    (t.const_mul _).mul_const _
  have n : ContinuousWithinAt (fun x ↦ chosen.H s (T x)) (Iio w) w := by
    unfold H dl dt dll
    fun_prop
  have q := ((n.sub m).mul a.val).tendsto
  have i := ((b.linear t s).sub (m.mul (h.flat_anchor k c u).continuousWithinAt)).tendsto
  have j := tendsto_nhds_unique q (i.congr' (e.mono fun _ y ↦ y.value.symm))
  refine ⟨?_,?_,?_,?_,?_,j⟩ <;> rw [r] <;> rfl

/-- The actual anchor is determined at the endpoint site itself.
No nearby family of cancellation sites is needed. -/
theorem Turn.end_cancel (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Ioo 0 w) (k : Option ℕ) (a c : Forest)
    (p : (siteBlock k (T w) s).Pivots) (z : siteDiv k (T w) s = 0) :
    anchored k true (node c a) (T w) =
      chosen.J s (T w) ((siteBlock k (T w) s).solve (sourceVector k a c s (T w)) 0) /
        chosen.cs s (T w) := by
  have r := h.end_red o hs k true (node c a)
  have e := (siteBlock k (T w) s).residual p r (h.end_transfer o hs k a c)
  unfold siteDiv at z
  rw [z,zero_mul] at e
  have pos : 0 < chosen.cs s (T w) :=
    mul_pos (mul_pos x_pos h.size_pos) (by have := hs.1; positivity)
  rw [eq_div_iff pos.ne',mul_comm]
  exact (sub_eq_zero.mp e).symm
/-- At an off-site turn, evaluation at the red root `p (T w)` determines the exact label anchor. -/
theorem Turn.end_exact (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (k : Option ℕ) (u : Forest) :
    anchored k false u (T w) =
      chosen.J (p (T w)) (T w) (stateW k false u (p (T w)) (T w)) /
        chosen.cs (p (T w)) (T w) := by
  have hs := (p_bounds h.size_pos h.upper).1
  have r := h.end_red o ⟨hs,o.small⟩ k false u
  have e := r.cancel (small_zero h.size_pos h.upper)
  have pos : 0 < chosen.cs (p (T w)) (T w) :=
    mul_pos (mul_pos x_pos h.size_pos) (by positivity)
  rw [e,mul_div_cancel_left₀ _ pos.ne']

end
end Domino.Motif.Eight
