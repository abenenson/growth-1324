module

public import Growth1324.Lower.Analytic.Turn.Graph.MarkerGain

/-! # Separated reduced slopes on two closed sets of graph fibers -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory
open Station Set
noncomputable section

variable {s t : ℝ}

theorem earlyRange (hs : s ∈ Icc 0 left) : s ∈ Icc 0 finish := by
  obtain ⟨_,a,b,c,_⟩ := geometry
  exact ⟨hs.1,hs.2.trans (a.trans (b.trans c)).le⟩

theorem lateRange (hs : s ∈ Icc right finish) : s ∈ Icc left finish := by
  obtain ⟨_,a,b,_⟩ := geometry
  exact ⟨(a.trans b).le.trans hs.1,hs.2⟩

/-- The early clock is unrestricted within the entire base, including zero. -/
theorem earlyLift (hs : s ∈ Icc 0 left) (ht : t ∈ Icc 0 thi) :
    M (lift s t) < -(19/10^29) := by
  have p : (s,t) ∈ base := baseRect ⟨earlyRange hs,ht⟩
  have w := wide_in_domain (seed_wide centerSeeds.2)
  have q : (Station.center.1,thi) ∈ base := project w
  have le := liftLe p q (hs.2.trans geometry.2.1.le) ht.2
  have gap : 1/10^27 ≤ Station.center.1 - s := by
    have h := hs.2
    unfold left at h
    linarith only [h]
  have a := slopeGap (liftMem p) w le topTime.2.1.le gap
  have b := (abs_lt.mp (WideTime.path.narrow _ centerSeeds.2)).2
  linarith only [a,b]

/-- The lower time endpoint and the right marker endpoint are included. -/
theorem lateLift (hs : s ∈ Icc right finish) (ht : t ∈ Icc tlo thi) :
    19/10^29 < M (lift s t) := by
  have w := wide_in_domain (seed_wide centerSeeds.1)
  have p : (Station.center.1,tlo) ∈ base := project w
  have q := bandBase (lateRange hs) ht
  have le := liftLe p q (geometry.2.2.1.le.trans hs.1) ht.1
  have gap : 1/10^27 ≤ s - Station.center.1 := by
    have h := hs.1
    unfold right at h
    linarith only [h]
  have a := slopeGap w (liftMem q) le ht.1 gap
  have b := (abs_lt.mp (WideTime.path.narrow _ centerSeeds.1)).1
  linarith only [a,b]

/-- The central upper fiber is a counterexample to moving the early test
all the way to the center. The central lower fiber instead rules out extending the late test. -/
theorem centerControls :
    ¬ M (lift Station.center.1 thi) < -(19/10^29) ∧
    ¬ 19/10^29 < M (lift Station.center.1 tlo) := by
  have a := (abs_lt.mp (WideTime.path.narrow _ centerSeeds.2)).1
  have b := (abs_lt.mp (WideTime.path.narrow _ centerSeeds.1)).2
  constructor <;> intro bad <;> linarith only [a,b,bad]

section
variable {x : Point} {u d : ℝ}

/-- The rate is bounded below by the direct time term. -/
theorem rateFloor (hx : x ∈ domain) : chosen.x ≤ rate x := by
  have a := domain_rect hx
  have b := div_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (ordered_remainder.Fz a) (zero_le_one.trans (Gt a)))
    ((Gz_neg WideTime.path hx).le.trans (by norm_num))
  unfold rate
  linarith only [Ft a,b]

/-- Only the linear system is used. Neither residual has to vanish. -/
theorem speedBalance (hx : x ∈ domain) (v : speed8 x u d) :
    M x + u * rate x = 0 := by
  simpa only [one_mul] using
    eliminate_rate WideTime.path hx (a := 1) (b := u) (c := d) (r := 1) v

theorem speedSigns (hx : x ∈ domain) (v : speed8 x u d) :
    (0 < u ↔ M x < 0) ∧ (u < 0 ↔ 0 < M x) := by
  have a := rate_pos WideTime.path hx
  have e := speedBalance hx v
  constructor
  · constructor
    · intro h
      linarith only [e,mul_pos h a]
    intro h
    by_contra! bad
    linarith only [e,h,mul_nonpos_of_nonpos_of_nonneg bad a.le]
  constructor
  · intro h
    linarith only [e,mul_neg_of_neg_of_pos h a]
  intro h
  by_contra! bad
  linarith only [e,h,mul_nonneg bad a.le]

theorem speedZero (hx : x ∈ domain) (v : speed8 x u d) :
    u = 0 ↔ M x = 0 := by
  have e := speedBalance hx v
  constructor
  · intro h
    simpa only [h,zero_mul,add_zero] using e
  intro h
  rw [h,zero_add] at e
  exact (mul_eq_zero.mp e).resolve_right (rate_pos WideTime.path hx).ne'

theorem speedValue (hx : x ∈ domain) (v : speed8 x u d) :
    u = -M x / rate x := by
  rw [eq_div_iff (rate_pos WideTime.path hx).ne']
  linarith only [speedBalance hx v]

end

variable {f : ℝ → Point}

theorem markerRange (hs : s ∈ Icc left finish) : s ∈ Icc 0 finish := by
  exact ⟨le_trans (by norm_num) (geometry.1.trans hs.1),hs.2⟩

/-- A nonnegative reduced residual suffices for entry into the clock band. -/
theorem bandEntry {t : ℝ} (hs : s ∈ Icc left finish) (ht : t ∈ Icc 0 thi)
    (e : 0 ≤ lossAt s t) : t ∈ Ioc tlo thi := by
  refine ⟨?_,ht.2⟩
  by_contra! a
  have l := (lossStrict (markerRange hs)).monotoneOn ht ⟨topTime.1.le,topTime.2.1.le⟩ a
  exact (l.trans_lt (bandSign hs)).not_ge e

theorem Track.clock (h : Track f) (hs : s ∈ Icc 0 finish) :
    size8 f s ∈ Icc 0 thi := by
  exact ⟨(h.box s hs).1.2.1,(h.box s hs).2.2.1⟩

theorem Track.bandClock (h : Track f) (hs : s ∈ Icc left finish) :
    size8 f s ∈ Ioc tlo thi := by
  exact bandEntry hs (h.clock (markerRange hs)) (h.zero s (markerRange hs)).ge

theorem Track.band (h : Track f) (hs : s ∈ Icc left finish) : f s ∈ wide := by
  rw [h.onGraph s (markerRange hs)]
  exact bandLift hs (Ioc_subset_Icc_self (h.bandClock hs))

theorem Track.earlyM (h : Track f) (hs : s ∈ Icc 0 left) :
    M (f s) < -(19/10^29) := by
  rw [h.onGraph s (earlyRange hs)]
  exact earlyLift hs (h.clock (earlyRange hs))

theorem Track.lateM (h : Track f) (hs : s ∈ Icc right finish) :
    19/10^29 < M (f s) := by
  rw [h.onGraph s (markerRange (lateRange hs))]
  exact lateLift hs (Ioc_subset_Icc_self (h.bandClock (lateRange hs)))

theorem Track.riseOn (h : Track f) (hs : s ∈ Icc 0 left) :
    ∀ u d, speed8 (f s) u d → 0 < u := by
  intro u d v
  exact (speedSigns (h.box s (earlyRange hs)) v).1.mpr
    ((h.earlyM hs).trans (by norm_num))

theorem Track.rise (h : Track f) :
    ∀ s ∈ Ioc 0 left, ∀ u d, speed8 (f s) u d → 0 < u := by
  exact fun _ hs ↦ h.riseOn (Ioc_subset_Icc_self hs)

theorem Track.fallOn (h : Track f) (hs : s ∈ Icc right finish) :
    ∀ u d, speed8 (f s) u d → u < 0 := by
  intro u d v
  exact (speedSigns (h.box s (markerRange (lateRange hs))) v).2.mpr
    (lt_trans (by norm_num) (h.lateM hs))

/-- Actual derivatives on the two closed intervals, for the same section. -/
theorem derivativeSigns : ∃ f, Track f ∧
    (∀ s ∈ Icc 0 left, 0 < deriv (size8 f) s) ∧
    ∀ s ∈ Icc right finish, deriv (size8 f) s < 0 := by
  obtain ⟨f,h⟩ := stationary
  exact ⟨f,h,fun _ hs ↦ h.riseOn hs _ _ (h.sec.speed (earlyRange hs)),
    fun _ hs ↦ h.fallOn hs _ _ (h.sec.speed (markerRange (lateRange hs)))⟩

end
end Domino.Motif.Eight.Trajectory
