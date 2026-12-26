module

public import Growth1324.Lower.Markers.Response.LastSource

/-! # The last-source triple at the actual point -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory
open Station Set
noncomputable section

open Spatial SourceBox
set_option maxHeartbeats 550000
set_option maxRecDepth 2048

def lastLeaf := flat tw * (wtJ 20 2490 + coordinate mw true * flat (LeafTop.rates actualSite).m)
def lastTree := jDen * (flat tw * flat (LeafTop.rates actualSite).y) / jCoupled
def lastPair := flat tw * (jDen + flat (at20 solve31.single) + jTy * flat (at20 rows31.zs)) / jCoupled
def lastTotal :=
  (lastLeaf + jPrice true * lastTree + jPrice false * lastPair) * (jTy / jCoupled) / jCs

theorem tyTracks : Spatial.Tracks actual.point jTy (fun x ↦ T x * Y x) := by
  exact (Spatial.size actualFits.t).mul (Spatial.free actualFits.z)

theorem lastTracks : Spatial.Tracks actual.point lastTotal (coefficient 3) := by
  have h := LeafTop.ratesSound actualFits
  have s := Spatial.marker actualFits.s
  have t : Spatial.Tracks actual.point (flat tw) T := Spatial.size actualFits.t
  have P : Spatial.Tracks actual.point jDen (fun x ↦ simpleDen (T x) (Y x)) :=
    (oneTracks (p := 20)).sub (tyTracks.mul (Spatial.fixed fixed20))
  have l : Spatial.Tracks actual.point lastLeaf (fun x ↦ T x * chosen.leafExtra (S x)) :=
    t.mul ((aTracks actualFits.digits).add (s.mul (Spatial.fixed h.m)))
  have a : Spatial.Tracks actual.point lastTree (fun x ↦ simpleDen (T x) (Y x) *
      (T x * chosen.y) / Short.D (T x) (Y x)) :=
    (P.mul (t.mul (Spatial.fixed h.y))).div coupledTracks shapeGuard
  have j := clockOnly (solved31 atClock).single
  have z := clockOnly (sources31 atClock).2.zs
  have b : Spatial.Tracks actual.point lastPair (fun x ↦ T x * (simpleDen (T x) (Y x) +
      Short.single (T x) + T x * Y x * Short.zs (T x)) / Short.D (T x) (Y x)) :=
    (t.mul ((P.add j).add (tyTracks.mul z))).div coupledTracks shapeGuard
  have r := (l.add ((priceTracks true).mul a)).add ((priceTracks false).mul b)
  apply Spatial.Tracks.transfer _ lastGerm
  exact (r.mul (tyTracks.div coupledTracks shapeGuard)).div csTracks freeGuards.2.2

def lastEntry : Triple20 :=
  ⟨⟨15557114938021217608,15557114938021217627,true⟩,
   ⟨26247769774363811219,26247769774363811274,true⟩,
   ⟨10260433724744365660,10260433724744365684,true⟩⟩

theorem lastRead : readFirst lastTotal = lastEntry := by
  decide +kernel

theorem lastSlot : atSlot 3 lastEntry := by
  rw [← lastRead]
  exact ⟨lastTracks.val,lastTracks.first true,lastTracks.first false⟩
/-- The certified last slot completes the factor bounds once slots 0 and 1 are supplied. -/
theorem twoMissing {a b : Triple20} (e : atSlot 0 a) (s : atSlot 1 b) :
    Trajectory.FactorFacts (completed a b lastEntry) := by
  exact fillFactors e s lastSlot

theorem lastControls :
    passes (lastEntry.s + rescaleSpeed 8 * lastEntry.y) = true ∧
    readFirst ((lastLeaf + jPrice true * lastTree) * (jTy / jCoupled) / jCs) ≠ lastEntry ∧
    readFirst ((lastLeaf + jPrice false * lastPair) * (jTy / jCoupled) / jCs) ≠ lastEntry := by
  decide +kernel

end
end Domino.Motif.Eight.Trajectory
