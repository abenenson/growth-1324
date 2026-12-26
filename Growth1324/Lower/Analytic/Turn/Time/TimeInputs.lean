module

public import Growth1324.Lower.Analytic.Turn.Time.FourEntries
public import Growth1324.Lower.Analytic.Turn.Sources.CornerInputs

/-! # Fixed coordinates, weights and time-dependent red inputs -/
@[expose] public section
namespace Domino.Motif.Eight.WideTime
open Station
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

open Spatial Filter Topology
variable {x : Point} {a b : Cell}

def fixedBox (a : Cell) : Box := ⟨a, .zero, .zero, .zero⟩
def timeBox (a b : Cell) : Box := ⟨a, .zero, b, .zero⟩
def markerBox (a : Cell) : Box := ⟨a, .one, .zero, .zero⟩

theorem constCert {c : ℝ} (h : Bound a c) : Cert x (fixedBox a) (fun _ ↦ c) := by
  refine ⟨analyticAt_const, h, ?_, ?_, ?_⟩
  · simpa [part, fixedBox] using zeroBound (p := 12)
  · simpa [timeD, fixedBox] using zeroBound (p := 12)
  rw [show part true (fun _ ↦ c) = fun _ ↦ 0 by funext y; simp [part]]
  simpa [timeD, fixedBox] using zeroBound (p := 12)

/-- A function of time alone has zero marker slope on a neighborhood. -/
theorem liftClock {g : ℝ → ℝ} {r : ℝ} (an : AnalyticAt ℝ g (T x))
    (d : HasDerivAt g r (T x)) (v : Bound a (g (T x))) (u : Bound b r) :
    Cert x (timeBox a b) (fun y ↦ g (T y)) := by
  have e := Short.spatialZero an true
  have t : HasFDerivAt T dt' x := dt'.hasFDerivAt
  refine ⟨an.comp (dt'.analyticAt x), v, ?_, ?_, ?_⟩
  · rw [e.eq_of_nhds]
    exact zeroBound
  · change Bound b (fderiv ℝ (g ∘ T) x (0,1,0))
    rw [(d.comp_hasFDerivAt x t).fderiv]
    change Bound b (r * 1)
    rwa [mul_one]
  rw [timeCongr e]
  simpa [timeD, timeBox] using zeroBound (p := 12)

theorem markerCert (h : Bound a (S x)) : Cert x (markerBox a) S := by
  have s : ∀ y, fderiv ℝ S y = ds := fun _ ↦ ds.hasFDerivAt.fderiv
  refine ⟨ds.analyticAt _, h, ?_, ?_, ?_⟩
  · rw [part, s]
    exact oneBound
  · rw [timeD, s]
    exact zeroBound
  rw [show part true S = fun _ ↦ 1 by funext y; rw [part, s]; rfl]
  simpa [timeD, markerBox] using zeroBound (p := 12)

theorem freeCert (h : Bound a (Y x)) : Cert x (fixedBox a) Y := by
  have z : ∀ y, fderiv ℝ Y y = dy := fun _ ↦ dy.hasFDerivAt.fderiv
  refine ⟨dy.analyticAt _, h, ?_, ?_, ?_⟩
  · rw [part, z]
    exact zeroBound
  · rw [timeD, z]
    exact zeroBound
  rw [show part true Y = fun _ ↦ 0 by funext y; rw [part, z]; rfl]
  simpa [timeD, fixedBox] using zeroBound (p := 12)

def sBox := markerBox SourceBox.row12.s
def tBox := timeBox SourceBox.row12.t .one
def zBox := fixedBox SourceBox.row12.z

theorem coords (h : x ∈ wide) : Cert x sBox S ∧ Cert x tBox T ∧ Cert x zBox Y := by
  have f := SourceBox.fits12 h
  exact ⟨markerCert f.s, liftClock (g := fun t ↦ t) analyticAt_id
    (hasDerivAt_id' _) f.t oneBound, freeCert f.z⟩

/-- Dropping clock dependence at the time coordinate fails on every point. -/
theorem frozenTime (x : Point) : ¬ Cert x (fixedBox SourceBox.row12.t) T := by
  intro h
  have e := h.clock.mem.2
  rw [timeD, (show fderiv ℝ T x = dt' from dt'.hasFDerivAt.fderiv)] at e
  change (1:ℝ) * (Compact.scale 12 : ℝ) ≤ (0:ℤ) at e
  norm_num [Compact.scale] at e

def unitBox := fixedBox Compact.Cell.one

theorem unitC : Cert x unitBox (fun _ ↦ 1) := by
  exact constCert oneBound

def xW := fixedBox (SourceBox.wt 12 (7265))
theorem xC : Cert x xW (fun _ ↦ chosen.x) := by
  exact constCert (SourceBox.xTracks (x := x) (p := 12) (by decide)).val

def jW := fixedBox (SourceBox.wt 12 (-2104))
theorem jC : Cert x jW (fun _ ↦ chosen.j) := by
  exact constCert (SourceBox.jTracks (x := x) (p := 12) (by decide)).val

def aW := fixedBox (SourceBox.wt 12 (2490))
theorem aC : Cert x aW (fun _ ↦ chosen.a) := by
  exact constCert (SourceBox.aTracks (x := x) (p := 12) (by decide)).val

def eW := fixedBox (SourceBox.wt 12 (-1581))
theorem eC : Cert x eW (fun _ ↦ chosen.e) := by
  exact constCert (SourceBox.eTracks (x := x) (p := 12) (by decide)).val

def hW := fixedBox (SourceBox.wt 12 (-794))
theorem hC : Cert x hW (fun _ ↦ chosen.h) := by
  exact constCert (SourceBox.hTracks (x := x) (p := 12) (by decide)).val

def bW := fixedBox (SourceBox.wt 12 (-726))
theorem bC : Cert x bW (fun _ ↦ chosen.b) := by
  exact constCert (SourceBox.bTracks (x := x) (p := 12) (by decide)).val

def iW := fixedBox (SourceBox.wt 12 (1805))
theorem iC : Cert x iW (fun _ ↦ chosen.i) := by
  exact constCert (SourceBox.iTracks (x := x) (p := 12) (by decide)).val

def oW := fixedBox (SourceBox.wt 12 (1063))
theorem oC : Cert x oW (fun _ ↦ chosen.o) := by
  exact constCert (SourceBox.oTracks (x := x) (p := 12) (by decide)).val

def twoW := fixedBox (SourceBox.wt 12 20000)
def threeW := fixedBox (SourceBox.wt 12 30000)

theorem twoC : Cert x twoW (fun _ ↦ 2) := by
  refine constCert ⟨rfl, ?_⟩
  norm_num [Compact.Cell.Holds, SourceBox.wt, Compact.Cell.constant, Compact.scale]

theorem threeC : Cert x threeW (fun _ ↦ 3) := by
  refine constCert ⟨rfl, ?_⟩
  norm_num [Compact.Cell.Holds, SourceBox.wt, Compact.Cell.constant, Compact.scale]

def vB := timeBox ⟨1515261483659,1515261483660,true⟩ ⟨5075021029423,5075021029424,true⟩
def uB := timeBox SharedRed.coarse.u SharedRed.coarse.du
def kB := timeBox SharedRed.coarse.k SharedRed.coarse.dk

/-- Carry the radical root and its slope down from the shared certificate. -/
theorem redInputs (h : x ∈ wide) :
    Cert x vB (fun y ↦ v (T y)) ∧ Cert x uB (fun y ↦ u (T y)) ∧
    Cert x kB (fun y ↦ k (T y)) := by
  have tc : Bound SharedRed.timeBox (T x) := SharedRed.common ⟨h.1.2.1, h.2.2.1⟩
  have a := SharedRed.timeDomain tc
  have b := (SourceBox.fits12 h).red
  have r := Short.redAnalytic (wide_rect h)
  refine ⟨liftClock (root_an a) (Short.v_deriv a) ?_ ?_,
    liftClock r.1 (Short.u_deriv a) b.valU b.slopeU,
    liftClock r.2.1 (Short.k_deriv a) b.valK b.slopeK⟩
  · exact SharedRed.widen (SharedRed.vBound tc) (by decide +kernel)
  exact SharedRed.widen (SharedRed.dvBound tc) (by decide +kernel)

end Domino.Motif.Eight.WideTime
