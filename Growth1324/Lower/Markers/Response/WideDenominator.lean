module

public import Growth1324.Lower.Markers.Response.ShapeCoefficients

/-! # Transport time-only factors and reconstruct the wide denominator -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory
open Station Set
noncomputable section

open Spatial SourceBox Saddle Filter
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

def at20 (a : Compact.Cell 31) : LogCell :=
  ⟨a.lo/10^11,-(-a.hi/10^11),a.ok⟩

theorem carry20 {a : Compact.Cell 31} {v : ℝ} (h : Bound a v) : Bound (at20 a) v := by
  refine ⟨h.ok,?_⟩
  have l := (Box.floor_le a.lo (10^11) (by norm_num)).trans h.mem.1
  have r := h.mem.2.trans (Box.ceil_ge a.hi (10^11) (by norm_num))
  norm_num [Compact.Cell.Holds,at20,Compact.scale] at l r ⊢
  constructor <;> linarith only [l,r]

def actualSite : Site 20 :=
  ⟨mw,tw,yw,⟨at20 SharedRed.fine.u,at20 SharedRed.fine.k,
    at20 SharedRed.fine.du,at20 SharedRed.fine.dk⟩⟩

theorem actualFits : Fits actualSite actual.point := by
  have h := actual.facts.2.1
  obtain ⟨s,t,y⟩ := input20 h
  have ht : T actual.point ∈ Icc tlo thi := ⟨h.1.2.1,h.2.2.1⟩
  have r := (SharedRed.shared ht).1
  exact ⟨by decide,Short.wide_region h,s,t,y,carry20 r.valU,carry20 r.valK,
    carry20 r.slopeU,carry20 r.slopeK⟩

def clockPoint : Point := (Station.center.1,T actual.point,Station.center.2.2)

theorem atClock : clockPoint ∈ seed := by
  have h := actual.facts.2.1
  exact ChordSigns.lineMem ⟨h.1.2.1,h.2.2.1⟩

theorem clockOnly {a : Compact.Cell 31} {g : ℝ → ℝ} (h : Timed clockPoint a g) :
    Spatial.Tracks actual.point (flat (at20 a)) (fun y ↦ g (T y)) := by
  exact Spatial.time h.an (carry20 h.val)

def jCoupled := flat (at20 solve31.a) - flat (at20 solve31.b) * coordinate yw false
/-- The jet `jCoupled` tracks the coupled denominator as size and free value vary near the actual point. -/
theorem coupledTracks :
    Spatial.Tracks actual.point jCoupled (fun y ↦ Short.D (T y) (Y y)) := by
  have e := solved31 atClock
  exact (clockOnly e.a).sub ((clockOnly e.b).mul (Spatial.free actualFits.z))

theorem csTracks :
    Spatial.Tracks actual.point jCs (fun y ↦ chosen.cs y.1 y.2.1) := by
  have o := Spatial.fixed (x := actual.point) (oneBound (p := 20))
  exact ((Spatial.fixed fixed20).mul (Spatial.size actualFits.t)).mul
    (o.add (o.div (Spatial.marker actualFits.s) freeGuards.1))

def jPrice (i : Bool) :=
  if i then (LeafTop.rates actualSite).u else (LeafTop.rates actualSite).w

theorem priceTracks (i : Bool) :
    Spatial.Tracks actual.point (jPrice i) (fun x ↦ tailPrice i x.1 x.2.1) := by
  have v := LeafTop.ratesSound actualFits
  cases i
  · apply v.w.transfer
    refine Eventually.of_forall fun x ↦ ?_
    change Short.dPair x.1 x.2.1 = chosen.dll x.1 x.2.1
    unfold Short.dPair Weights.dll Weights.twoExtra
    ring
  apply v.u.transfer
  refine Eventually.of_forall fun x ↦ ?_
  change Short.dTree x.1 x.2.1 = chosen.dt x.1 x.2.1
  unfold Short.dTree Weights.dt Weights.treeExtra
  ring

def jShape (i : Bool) := jPrice i * (jTy/jCoupled) / jCs

theorem shapeGuard : 0 < jCoupled.v.lo := by
  decide +kernel

theorem shapeTracks (i : Bool) :
    Spatial.Tracks actual.point (jShape i) (coefficient (tailIndex i)) := by
  have z := (Spatial.size actualFits.t).mul (Spatial.free actualFits.z)
  exact (((priceTracks i).mul (z.div coupledTracks shapeGuard)).div csTracks
    freeGuards.2.2).transfer (tailGerm i)

end
end Domino.Motif.Eight.Trajectory
