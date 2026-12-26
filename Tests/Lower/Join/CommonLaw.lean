module

public import Growth1324.Lower.FiniteHalf
public import Tests.Lower.Samples.TargetTableJoin
public import Growth1324.Lower.Markers.Cells.FixedLineCells
public import Tests.Support.Shared.Refuses

/-! # Hostile controls for the binder

Small invented numbers only. No value here comes from a production table. `refuses`
shows that one term has a wrong type; it does not show that a statement is false. -/
@[expose] public section
namespace Domino.Motif.Bind
open Finset Forest Predictor Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
open Transport Transport.Gibbs Eight Eight.Trajectory
noncomputable section

/-! ## The target -/

/-- The target 11.00001 is a different grid and a different rate. -/
theorem target_control : Join.grid ≠ 1100001*10^19 ∧
    Cuts.rate Join.grid ≠ 100000/1100001 := by
  constructor
  · norm_num [Join.grid]
  rw [rate_frac]
  norm_num

/-- A price test of the older menu cannot stand in for one of the bracket. The hypothesis has the
rate and the denominator of `bracket_test`, so only the menu differs. -/
theorem old_test_control
    (_old : (Chart.menu Domino.Pruned.marks Chart.legal_pruned).Checked
      (Cuts.rate Join.grid) (den Join.grid root8)) : True := by
  have _ : (Chart.menu Chart.Bracket.reprs Chart.Bracket.legal).Checked
      (Cuts.rate Join.grid) (den Join.grid root8) := bracket_test
  refuses
    have _ : (Chart.menu Chart.Bracket.reprs Chart.Bracket.legal).Checked
      (Cuts.rate Join.grid) (den Join.grid root8) := _old
  trivial

/-! ## The common law -/

variable {m : Menu}

/-- A changed rate column is not absorbed by the site tables. -/
theorem rate_control {R R' : RateTable} {S : FloorTable} {hr : RateLaw m R}
    {hr' : RateLaw m R'} {hs : FloorLaw m S} {f : Forest} (hf : f ∈ m.labels)
    (ne : R.rate true f 0 ≠ R'.rate true f 0) :
    ¬ SameRates (frozenOf R S hr hs) (frozenOf R' S hr' hs) := by
  intro h
  have e := h true f hf 0 (by decide)
  rw [rate_low (Nat.zero_le 4),rate_low (Nat.zero_le 4)] at e
  apply ne
  have p : ((10:ℝ)^16) ≠ 0 := by norm_num
  unfold tick at e
  exact_mod_cast (div_left_inj₀ p).mp e

/-- Positive twin: slack may change freely. -/
theorem slack_control {R : RateTable} {S S' : FloorTable} (hr : RateLaw m R)
    (hs : FloorLaw m S) (hs' : FloorLaw m S') :
    SameRates (frozenOf R S hr hs) (frozenOf R S' hr hs') := sameRates

/-- A law with another base has no binding, whatever its table. -/
theorem base_control (f : Frozen m) (t : Ticks) (h : f.base ≠ base8) : ¬ Binds f t :=
  fun b ↦ h b.base

/-- The analytic half at one packet cannot be joined to the finite half at another. -/
theorem mixed_law_control {κ : Type} [Fintype κ] [DecidableEq κ] {B : Prices κ}
    {A : Assignment m B} {P P' : LawPacket m} {x y : κ → ℝ} {r : ℝ}
    (F : Finite80 P A x y r) (heavy' : ¬ P'.law.Small reciprocal8)
    (heavy : ¬ P.law.Small reciprocal8) : (11000001/1000000:ℝ) ≤ stanleyWilf1324 := by
  have _ := fun F' : Finite80 P' A x y r ↦ F'.bound_of_heavy heavy'
  refuses exact F.bound_of_heavy heavy'
  exact F.bound_of_heavy heavy

/-! ## Guards -/

/-- The ratio guard refuses a doubling. `depth_zero_needed` in `Tests.Lower.Analytic.Slope.HeadTerm` has a lawful table with that jump. -/
theorem guard_control : ratioGuard (2*baseN) baseN = false ∧ ratioGuard baseN baseN = true ∧
    ratioGuard 0 baseN = false := by decide +kernel

/-- The ratio guard accepts the pairs (16,10) and (10,7).
It refuses the pair (16,7). -/
theorem leaf_chain : ratioGuard 16 10 = true ∧ ratioGuard 10 7 = true ∧
    ratioGuard 16 7 = false := by decide +kernel

/-! ## Discounts -/

/-- The exponential is rounded DOWN at every squaring. A value above it is refused. -/
theorem exp_control : PayLaw 40 (shift 0 0 14) 0 (-200000000000000) 0 ∧
    ¬ PayLaw 40 (shift 0 0 14) 0 (-200000000000000) (10^16) := by decide +kernel

/-- Too large an exponent is refused before any exponential is formed. -/
theorem expo_control : ¬ ExpoLaw (shift 0 0 14) 0 0 := by decide +kernel

/-- The point must stay in the transport box. -/
theorem box_control (k : ℕ) (Y e w : ℤ) : ¬ PayLaw k Y 12501 e w :=
  fun h ↦ absurd h.1.2 (by decide)

/-! ## Bills, chain and plans -/

/-- Directed products use the opposite end for a negative factor. -/
theorem sign_control : upperZ (-1) 2 7 = -2 ∧ lowerZ (-1) 2 7 = -7 ∧
    upperZ 1 2 7 = 7 ∧ lowerZ 1 2 7 = 2 := by decide

/-- A pass may not start with balance 1. -/
theorem start_control (U H s i : ℕ → ℤ) (n u : ℕ) (P : PassTable) (h : P.V 0 = 1) :
    ¬ PassLaw U H s i n u P := by
  rintro ⟨z,_⟩
  rw [h] at z
  exact absurd z (by decide)

/-- Outside the retained label neither a step nor an increment is available. -/
theorem outside_control {U H s i : ℕ → ℤ} {n u k : ℕ} {P : PassTable}
    (h : PassLaw U H s i n u P) (hk : k < u) (far : n < u-k) : P.step k = 0 ∧ P.inc k = 0 := by
  obtain ⟨_,_,a,b,_⟩ := h.2 k (mem_range.mpr hk)
  rw [ite_eq_right (not_le.mpr far)] at a b
  exact ⟨le_antisymm a.2 a.1,le_antisymm b.2 b.1⟩

/-- Seventy-nine sites are not eighty. The table is a total function on `Fin 80`. -/
theorem count_control {κ : Type} [Fintype κ] [DecidableEq κ] {B : Prices κ}
    {A : Assignment m B} {P : LawPacket m} {x y : κ → ℝ} {g : ℕ} {r : ℝ}
    (Z : Shared P A x y g r) (tables : Fin 80 → SiteTable κ)
    (part : ∀ a : Fin 80, a ≠ 79 → SiteLaw Z a (tables a)) : True := by
  have _ := fun last : SiteLaw Z 79 (tables 79) ↦
    allSites Z tables fun a ↦ if h : a = 79 then h ▸ last else part a h
  refuses have := allSites Z tables part
  trivial

end
end Domino.Motif.Bind

/-! ## Slices and jets -/

namespace Domino.Motif.Eight.Trajectory
open Station Spatial Arith
noncomputable section

/-- A divisor cell that contains zero has neither sign, so no division is certified. -/
theorem zero_divisor_control : ¬ SCell.Safe (⟨⟨-1,1,true⟩⟩ : SCell 0) ∧
    SCell.Safe (⟨⟨-2,-1,true⟩⟩ : SCell 0) ∧ SCell.Safe (⟨⟨1,2,true⟩⟩ : SCell 0) := by
  refine ⟨?_,.inr (by decide),.inl (by decide)⟩
  rintro (h|h)
  · exact absurd h (by decide)
  exact absurd h (by decide)

/-- With the library's own quotient a negative divisor sets the validity bit to false. -/
theorem negative_divisor_control :
    ((⟨6,6,true⟩ : Compact.Cell 0)/⟨-2,-2,true⟩).ok = false ∧
    ((-(⟨6,6,true⟩ : Compact.Cell 0))/(-⟨-2,-2,true⟩)) = ⟨-3,-3,true⟩ := by decide

/-- The slope `actual.slope` is nonzero. -/
theorem slope_control : actual.slope ≠ 0 := by
  have h := actualStrict.1
  intro e
  rw [e] at h
  norm_num at h

/-- Freezing the size is not harmless off the line: it forgets every change of size. -/
theorem pin_control (s t t' y : ℝ) : pin (s,t,y) = pin (s,t',y) := rfl

/-- At zero the seam holds. At any scalar that the total toll moves, the summed
rows are NOT the bridge's solve at that scalar, unless the anchor line itself vanishes. -/
theorem anchor_control {m : Menu} (f : Frozen m) {b r : ℝ}
    (moved : tollSum f (fun _ _ ↦ b) ≠ b) (line : gammaLine r ≠ 0) :
    rowTotal f b r ≠ atAnchor f b r := by
  intro e
  have s := congrFun (atAnchor_shift f (tollSum f fun _ _ ↦ b) b) r
  rw [← rowTotal_anchor,e] at s
  have z : (tollSum f (fun _ _ ↦ b)-b) • gammaLine r = 0 :=
    add_left_cancel (s.symm.trans (add_zero _).symm)
  exact (smul_ne_zero (sub_ne_zero.mpr moved) line) z

/-- Positive twin: at zero the seam holds for every frozen law. -/
theorem anchor_zero_control {m : Menu} (f : Frozen m) (r : ℝ) :
    atAnchor f 0 r = rowTotal f 0 r := (bridgeShape f).zero r

/-- A fact at the marker `7/20` cannot stand in for one at `19/100`, because each fact names its own
marker. The two terms differ in the first fact only, and it is about the slice `b` in both. -/
theorem slice_control {m : Menu} {a b c : SliceTable 20} (h : Bind.TwelveFacts m a b c)
    (low' : Bind.SliceFacts m (19/100) b) (near' : Bind.SliceFacts m (7/20) a) : True := by
  have _ : Bind.TwelveFacts m b a c := ⟨low',near',h.far⟩
  refuses have _ : Bind.TwelveFacts m b a c := ⟨h.near,near',h.far⟩
  trivial

/-- A label set without one of its first children is refused. This set is not a menu. -/
theorem closure_control : ¬ Needs ({.nil,.node (.node .nil .nil) .nil} : Finset Forest) := by
  intro n
  have h := (n.child (c := .node .nil .nil) (a := .nil) (by simp)).1
  simp at h

end
end Domino.Motif.Eight.Trajectory
