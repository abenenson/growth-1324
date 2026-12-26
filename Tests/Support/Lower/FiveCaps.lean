module

public import Growth1324.Lower.Analytic.Slope.Turn.AnchorInterval

/-! # The same box from five caps

`Growth1324.Lower.Analytic.Slope.Turn.AnchorInterval` bounds the anchor total by the sum of the absolute
tolls, one term per listed row. The theorem `Turn.stateSum_le` uses that the signed tolls telescope along
promotion. It gives an upper end with one term per depth: the logarithm of the cap of the empty label
over the base. This file states that end with the same factor `cutRead`, and as a cell from the five
stored caps. It is an alternative to `betaV_cell`. Neither result uses the other. -/
@[expose] public section

namespace Domino.Motif.Eight
open Weights Forest Set Checker.Direct.Cuts SignedToll
noncomputable section

variable {m : Menu} (f : Frozen m) {T Y : ℝ → ℝ} {w D s : ℝ}

theorem SignedToll.slotCap_nonneg {d : ℕ} (hd : d ≤ 4) : 0 ≤ slotCap f d :=
  sub_nonneg.mpr (Real.log_le_log f.positive ((slot_ge f d nil).trans (slot_le f hd nil)))

/-- `Turn.stateSum_le` with the cut series at the endpoint. -/
theorem Turn.stateSum_caps (h : Turn T Y w D) (o : OffSite w (T w) (Y w)) (hs : s ∈ Icc 0 w) :
    stateSum f s (T w) ≤ (∑ d ∈ Finset.range 5, slotCap f d)*cutMass w (T w) := by
  have a := h.all_val o hs (G := cutCount) fun b ↦ (abs_of_nonneg (cut_range b).1).le
  have c := h.all_val o hs (G := fun _ ↦ 1) fun b ↦ by rw [abs_one]; exact cutCount_one b
  have top := h.all_val o ⟨h.pos.le,le_rfl⟩ (G := cutCount)
    fun b ↦ (abs_of_nonneg (cut_range b).1).le
  have one : 0 ≤ (six allCount (fun _ ↦ 1) s (T w)).val :=
    hasSum_le (fun q ↦ mul_nonneg (mul_nonneg (all_raw_nn h.size_pos.le q) zero_le_one)
      (zero_le_one.trans (marker_mono hs.1 le_rfl _).1)) hasSum_zero c
  have up : (six allCount cutCount s (T w)).val ≤ cutMass w (T w) := by
    unfold cutMass
    rw [top.tsum_eq]
    have term (q : Pair) : weighed allCount cutCount (chosen.marker s) (T w) q ≤
        weighed allCount cutCount (chosen.marker w) (T w) q :=
      mul_le_mul_of_nonneg_left (marker_mono hs.1 hs.2 _).2
        (mul_nonneg (all_raw_nn h.size_pos.le q) (cut_range _).1)
    exact hasSum_le term a top
  refine (h.stateSum_le f o hs).trans (mul_le_mul_of_nonneg_left ?_
    (Finset.sum_nonneg fun d hd ↦ slotCap_nonneg f (Nat.le_of_lt_succ (Finset.mem_range.mp hd))))
  linarith only [one,up]

namespace Trajectory

theorem betaV_caps : betaV f actual.point.2.1 ∈
    Icc 0 ((∑ d ∈ Finset.range 5, slotCap f d)*cutRead actual.point 0) := by
  have z : stateSum f 0 actual.point.2.1 = betaV f actual.point.2.1 :=
    actual.cert.turn.stateSum_zero f actual.cert.off
  have u : stateSum f 0 actual.point.2.1 ≤
      (∑ d ∈ Finset.range 5, slotCap f d)*cutMass actual.marker actual.point.2.1 :=
    actual.cert.turn.stateSum_caps f actual.cert.off ⟨le_rfl,actual.cert.turn.pos.le⟩
  refine ⟨(betaV_box f).1,?_⟩
  rw [← z]
  exact u.trans (mul_le_mul_of_nonneg_left actual_cut_envelope
    (Finset.sum_nonneg fun d hd ↦ slotCap_nonneg f (Nat.le_of_lt_succ (Finset.mem_range.mp hd))))

end Trajectory
end
end Domino.Motif.Eight

namespace Domino.Motif.Bind
open Finset Forest Eight Eight.Trajectory Eight.Spatial Eight.SignedToll
noncomputable section

variable {m : Menu}

/-- One logarithm per depth. -/
def slotCells (R : RateTable) : Compact.Cell (12+8) :=
  collect (range 5) fun d ↦ logTicks (R.cap .nil d) baseN

/-- The caps are close enough to the base for the logarithm cells. -/
def slotTest (R : RateTable) : Bool :=
  decide (∀ d ∈ range 5, ratioGuard (R.cap .nil d) baseN = true)

theorem slotBound (P : LawPacket m) (g : slotTest P.rates = true) :
    Bound (slotCells P.rates) (∑ d ∈ range 5, slotCap P.law d) := by
  simp only [slotTest,decide_eq_true_eq] at g
  refine collectBound fun d hd ↦ ?_
  have ok := g d hd
  have pos : 0 < P.rates.cap .nil d := by
    simp only [ratioGuard,decide_eq_true_eq] at ok
    exact ok.1
  have e : slotCap P.law d = Real.log ((P.rates.cap .nil d : ℝ)/(baseN : ℝ)) := by
    change Real.log (tick (P.rates.cap .nil d))-Real.log base8 = _
    rw [← tick_base,← Real.log_div (tick_pos pos).ne' (tick_pos (by decide)).ne',tick,tick,
      div_div_div_cancel_right₀ (by norm_num)]
  rw [e]
  exact logSound ok

def slotBox (R : RateTable) : Compact.Cell (12+8) :=
  spanCell .zero (slotCells R*fineCell 8 BlockDiv.cutReadCell)

/-- If `slotTest` passes, the five empty-label caps give a cell around the anchor total. -/
theorem slotFacts (P : LawPacket m) (g : slotTest P.rates = true) :
    Bound (slotBox P.rates) (betaV P.law actual.point.2.1) :=
  zeroBound.span ((slotBound P g).mul (cutReadBound.toFine 8)) (betaV_caps P.law)

end
end Domino.Motif.Bind
