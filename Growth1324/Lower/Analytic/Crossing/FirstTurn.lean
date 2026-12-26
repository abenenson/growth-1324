module

public import Growth1324.Lower.Analytic.Crossing.StationaryTube
public import Growth1324.Lower.Analytic.Crossing.RedRootBounds

/-! # From glued stationary boxes to the first physical turn -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section

/-- The linear system solved by the slope enclosure in each box. -/
def speed8 (z : Point) (u d : ℝ) :=
  fderiv ℝ (critical kernel8) z (1,u,d) = (1,0,0)

variable {a b x : ℝ} {F : ℝ → Point}

def size8 (F : ℝ → Point) (s : ℝ) := (F s).2.1
def value8 (F : ℝ → Point) (s : ℝ) := (F s).2.2

theorem Section8.coords (h : Section8 F a b) (hx : x ∈ Icc a b) :
    F x = (x,size8 F x,value8 F x) := by
  have e := congrArg Prod.fst (h.eqn x hx).self_of_nhds
  exact Prod.ext e rfl

theorem Section8.pair (h : Section8 F a b) (hx : x ∈ Icc a b) :
    AnalyticAt ℝ (size8 F) x ∧ AnalyticAt ℝ (value8 F) x := by
  have e := analyticAt_snd.comp (h.smooth x hx)
  exact ⟨analyticAt_fst.comp e,analyticAt_snd.comp e⟩

/-- Differentiate the full stationary germ, including across joins. -/
theorem Section8.speed (h : Section8 F a b) (hx : x ∈ Icc a b) :
    speed8 (F x) (deriv (size8 F) x) (deriv (value8 F) x) := by
  obtain ⟨t,y⟩ := h.pair hx
  have e : F =ᶠ[𝓝 x] (fun s ↦ (s,size8 F s,value8 F s)) := by
    filter_upwards [h.eqn x hx] with s hs
    have g := congrArg Prod.fst hs
    exact Prod.ext g rfl
  have v := ((hasDerivAt_id' x).prodMk
    (t.differentiableAt.hasDerivAt.prodMk y.differentiableAt.hasDerivAt)).congr_of_eventuallyEq e
  have c := (h.rank x hx).1.differentiableAt.hasFDerivAt.comp_hasDerivAt x v
  have u : HasDerivAt axis8 (1,0,0) x :=
    (hasDerivAt_id' x).prodMk ((hasDerivAt_const x 0).prodMk (hasDerivAt_const x 0))
  exact c.unique (u.congr_of_eventuallyEq (h.eqn x hx))

/-- The numerical turn box. Size bounds use the radius of the crossing tile. -/
def crossingSize (t : ℝ) :=
  |10^42 * t - 177079160328087554279719614276795917429311| ≤ 125010000000000

theorem crossingSize.range {t : ℝ} (ht : crossingSize t) : t ∈ turnSizes := by
  obtain ⟨a,b⟩ := abs_le.mp ht
  constructor <;> linarith only [a,b]

/-- For `2/5 ≤ w`, the two block tests and the crossing size box give `t ≤ 1/5` and `OffSite w t y`. -/
theorem crossingSize.off {w t y : ℝ} (ht : crossingSize t) (hw : 2/5 ≤ w)
    (blocks : ∀ k ∈ ({none,some 0} : Set (Option ℕ)),
      (frozenBlock k (w,t,y)).Pivots ∧ (frozenBlock k (w,t,y)).divisor w ≠ 0) :
    t ≤ 1/5 ∧ OffSite w t y := by
  have u := ht.range.2
  have r := (red_bracket ht.range).1.2
  refine ⟨u.trans (by norm_num),offSite_pair (r.trans_le ?_)
    (blocks none (by simp)) (blocks (some 0) (by simp))⟩
  exact le_trans (by norm_num) hw

/-- The slope tests need only enclose solutions of a linear system on the glued section.
The returned zero has that same tangent, so all further tests can use the same box. -/
theorem Section8.turn (h : Section8 F 0 b) (start : F 0 = startPoint)
    (ha : 2/5 ≤ a) (ab : a ≤ b) (hb : b ≤ 1)
    (rise : ∀ s ∈ Ioc 0 a, ∀ u d, speed8 (F s) u d → 0 < u)
    (fall : ∀ u d, speed8 (F b) u d → u < 0)
    (box : ∀ s ∈ Ioo a b, crossingSize (size8 F s) ∧
      safeAt s (size8 F s) (value8 F s) ∧
      ∀ k ∈ ({none,some 0} : Set (Option ℕ)),
        (frozenBlock k (F s)).Pivots ∧ (frozenBlock k (F s)).divisor s ≠ 0) :
    ∃ w ∈ Ioo a b, ∃ D, Turn (size8 F) (value8 F) w D ∧
      OffSite w (size8 F w) (value8 F w) ∧ speed8 (F w) 0 D ∧ crossingSize (size8 F w) := by
  have ap : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have sub (s : ℝ) (hs : s ∈ Ioo a b) : s ∈ Icc 0 b := ⟨ap.le.trans hs.1.le,hs.2.le⟩
  have graph (s : ℝ) (hs : s ∈ Icc 0 b) :
      AnalyticAt ℝ (size8 F) s ∧ AnalyticAt ℝ (value8 F) s ∧
        critical kernel8 (s,size8 F s,value8 F s) = (s,0,0) := by
    refine ⟨(h.pair hs).1,(h.pair hs).2,?_⟩
    rw [← h.coords hs]
    exact (h.eqn s hs).self_of_nhds
  have test (s : ℝ) (hs : s ∈ Ioo a b) : size8 F s ≤ 1/5 ∧
      safeAt s (size8 F s) (value8 F s) ∧ OffSite s (size8 F s) (value8 F s) := by
    obtain ⟨sz,sa,bl⟩ := box s hs
    rw [h.coords (sub s hs)] at bl
    have j := sz.off (ha.trans hs.1.le) bl
    exact And.intro j.1 (And.intro sa j.2)
  obtain ⟨w,hw,t,o⟩ := first_turn (T := size8 F) (Y := value8 F) ap ab hb
    (by rw [size8,start]; rfl) (by rw [value8,start]; rfl)
    graph (fun s hs ↦ rise s hs _ _ (h.speed ⟨hs.1.le,hs.2.trans ab⟩))
    (fall _ _ (h.speed (right_mem_Icc.mpr (ap.le.trans ab)))) test
  have sp := h.speed (sub w hw)
  have d := t.flat.derivWithin (uniqueDiffWithinAt_Iio w)
  rw [(h.pair (sub w hw)).1.differentiableAt.derivWithin (uniqueDiffWithinAt_Iio w)] at d
  rw [d] at sp
  exact ⟨w,hw,_,t,o,sp,(box w hw).1⟩

end
end Domino.Motif.Eight
