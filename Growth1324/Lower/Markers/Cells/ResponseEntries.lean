module

public import Growth1324.Lower.Markers.Cells.LeafJets

/-! # Two entries of the actual six-coordinate response -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory
open Station Spatial SourceBox Filter Topology
noncomputable section

def jShared := jH * jLeg

theorem sharedJet : Spatial.Tracks actual.point jShared
    (fun x ↦ baseH (T x) (Y x) * pathLeg (S x) (T x) (Y x)) :=
  hJet.mul legJet

def emptyAssembly (A L B W N H J Q R C : Spatial.Jet 20) :=
  let shared := H * L
  let load := shared * (B + W * J)
  H * (Q * (A * shared + H * ((load + load) + N)) + shared * W * R) / C

def jEmpty := emptyAssembly lastLeaf jLeg jBand (jPrice false) jTail jH
  (flat (at20 solve31.single)) jShiftQ jShiftJ jCs

/-- Prove the product rule on jet variables. In particular, definitional
equality here cannot evaluate the concrete directed cells. -/
theorem flowD_tracks {x : Point}
    {A L B W N H J Q R C : Spatial.Jet 20}
    {a l b w n h j q r c : Point → ℝ}
    (da : Spatial.Tracks x A a) (dl : Spatial.Tracks x L l)
    (db : Spatial.Tracks x B b) (dw : Spatial.Tracks x W w)
    (dn : Spatial.Tracks x N n) (dh : Spatial.Tracks x H h)
    (dj : Spatial.Tracks x J j) (dq : Spatial.Tracks x Q q)
    (dr : Spatial.Tracks x R r) (dc : Spatial.Tracks x C c) (pos : 0 < C.v.lo) :
    Spatial.Tracks x (emptyAssembly A L B W N H J Q R C)
      (fun y ↦ flowD (a y) (l y) (b y) (w y) (n y) (h y) (j y) (q y) (r y) / c y) := by
  have shared := dh.mul dl
  have load := shared.mul (db.add (dw.mul dj))
  have left := (da.mul shared).add (dh.mul ((load.add load).add dn))
  have right := (shared.mul dw).mul dr
  dsimp only [emptyAssembly,flowD]
  exact (dh.mul ((dq.mul left).add right)).div dc pos

theorem emptyLeafTracks : Spatial.Tracks actual.point lastLeaf
    (fun x ↦ T x * chosen.leafExtra (S x)) := by
  have h := LeafTop.ratesSound actualFits
  have t : Spatial.Tracks actual.point (flat tw) T := Spatial.size actualFits.t
  exact t.mul ((aTracks actualFits.digits).add
    ((Spatial.marker actualFits.s).mul (Spatial.fixed h.m)))

theorem pairPriceTracks : Spatial.Tracks actual.point (jPrice false)
    (fun x ↦ chosen.dll (S x) (T x)) :=
  priceTracks false

theorem singleClockTracks : Spatial.Tracks actual.point (flat (at20 solve31.single))
    (fun x ↦ Short.single (T x)) :=
  clockOnly (solved31 atClock).single

theorem emptyRatioTracks : Spatial.Tracks actual.point jEmpty emptyRatio := by
  have result := flowD_tracks emptyLeafTracks legJet bandJet pairPriceTracks tailJet
    hJet singleClockTracks shiftQJet shiftJJet csTracks freeGuards.2.2
  unfold jEmpty
  apply result.transfer
  exact Eventually.of_forall fun _ ↦ rfl

theorem emptyTracks : Spatial.Tracks actual.point jEmpty (coefficient 0) :=
  emptyRatioTracks.transfer emptyGerm

def jSingle := jPrice false * (flat tw * jShared / jCoupled) * jShiftQ / jCs

theorem shared_leaf (x : Point) :
    baseH (T x) (Y x) * pathLeg (S x) (T x) (Y x) =
      aL (T x) (u (T x)) (Y x) (lastSix (S x) (T x)) (wholeSix (S x) (T x)) := by
  rw [(Short.sources (T x) (Y x) (S x)).leaf,Short.ellRow,← Short.simple,baseH,pathLeg,leafPart]
  ring

theorem singleTracks : Spatial.Tracks actual.point jSingle (coefficient 1) := by
  have t : Spatial.Tracks actual.point (flat tw) T := Spatial.size actualFits.t
  have a := (t.mul sharedJet).div coupledTracks shapeGuard
  have r := ((pairPriceTracks.mul a).mul shiftQJet).div csTracks freeGuards.2.2
  unfold jSingle
  apply r.transfer
  apply EventuallyEq.trans _ singleGerm
  refine Eventually.of_forall fun x ↦ ?_
  dsimp only
  rw [shared_leaf]
  rfl

def emptyEntry := readFirst jEmpty
def singleEntry := readFirst jSingle

theorem emptySlot : atSlot 0 emptyEntry :=
  ⟨emptyTracks.val,emptyTracks.first true,emptyTracks.first false⟩

theorem singleSlot : atSlot 1 singleEntry :=
  ⟨singleTracks.val,singleTracks.first true,singleTracks.first false⟩
/-- Certify the completed response factors using the empty and singleton slot bounds. -/
theorem completedFactors : Trajectory.FactorFacts (completed emptyEntry singleEntry lastEntry) :=
  twoMissing emptySlot singleSlot

end
end Domino.Motif.Eight.Trajectory
