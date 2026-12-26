module

public import Growth1324.Lower.Markers.Response.PerturbedKernel
public import Growth1324.Lower.Markers.Response.SingletonSource

/-! # Jets of the shared leaf and the child variations -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory
open Station Spatial SourceBox
noncomputable section

def gapJet := SourceBox.gap actualSite
def pureJet := pureRow actualSite gapJet
def cutJet := cutRow actualSite gapJet

theorem actualCuts : CutFacts actual.point gapJet pureJet cutJet :=
  soundCut actualFits rfl (by decide +kernel) rfl rfl

def jAlpha := wtJ 20 2490 + flat (at20 factors31.a1) * coordinate yw false
def jLam := flat (at20 factors31.b0) + flat (at20 factors31.b1) * coordinate yw false
def jMu := flat (at20 factors31.c0) + flat (at20 factors31.c1) * coordinate yw false
def jValue := (jAlpha + jLam * pureJet) * pureJet + jMu * cutJet
def jLastRow := jValue + (jLam + jMu) * pureJet
def jTreeRow := jLastRow + jMu * pureJet
def jPairRow := jLastRow + (jLam + jMu) * pureJet

def cutInput (g : ℝ → ℝ → ℝ → ℝ → ℝ) (x : Point) :=
  g (T x) (Y x) (pureValue (S x) (T x)) (cutValue (S x) (T x))

theorem actualRows :
    Spatial.Tracks actual.point jLastRow (cutInput Short.last) ∧
    Spatial.Tracks actual.point jTreeRow (cutInput Short.tree) ∧
    Spatial.Tracks actual.point jPairRow (cutInput Short.pair) := by
  have f := (sources31 atClock).1
  have z : Spatial.Tracks actual.point (coordinate yw false) Y := Spatial.free actualFits.z
  have r := actualCuts.pure
  have w := actualCuts.original actualFits.region
  have a := (aTracks actualFits.digits).add ((clockOnly f.a1).mul z)
  have l := (clockOnly f.b0).add ((clockOnly f.b1).mul z)
  have m := (clockOnly f.c0).add ((clockOnly f.c1).mul z)
  have v := ((a.add (l.mul r)).mul r).add (m.mul w)
  have inc := (l.add m).mul r
  have j : Spatial.Tracks actual.point jLastRow (cutInput Short.last) := by
    unfold jLastRow jValue jAlpha jLam jMu
    exact v.add inc
  unfold jTreeRow jPairRow jMu jLam
  exact ⟨j,j.add (m.mul r),j.add inc⟩

def jLeg := coordinate yw false * (jDen + flat tw * flat tw * jLastRow)
def jBand := jDen * (flat (LeafTop.rates actualSite).y * jPrice true + jPrice false) +
  jPrice false * (jTy * flat (at20 rows31.zs))
def jTail := jTy * flat tw * flat tw *
  (flat (LeafTop.rates actualSite).y * jPrice true * jTreeRow + jPrice false * jPairRow)
def jH := flat tw / jCoupled

theorem denJet : Spatial.Tracks actual.point jDen (fun x ↦ simpleDen (T x) (Y x)) :=
  (oneTracks (p := 20)).sub (tyTracks.mul (Spatial.fixed fixed20))

theorem legJet : Spatial.Tracks actual.point jLeg (fun x ↦ pathLeg (S x) (T x) (Y x)) := by
  have t := Spatial.size actualFits.t
  exact (Spatial.free actualFits.z).mul (denJet.add ((t.mul t).mul actualRows.1))

theorem bandJet : Spatial.Tracks actual.point jBand (fun x ↦ bandPart (S x) (T x) (Y x)) := by
  have y := (LeafTop.ratesSound actualFits).y
  have a := (Spatial.fixed (x := actual.point) y).mul (priceTracks true)
  have z := clockOnly (sources31 atClock).2.zs
  exact (denJet.mul (a.add (priceTracks false))).add ((priceTracks false).mul (tyTracks.mul z))

theorem tailJet : Spatial.Tracks actual.point jTail (fun x ↦ pathTail (S x) (T x) (Y x)) := by
  have t := Spatial.size actualFits.t
  have y := (LeafTop.ratesSound actualFits).y
  have a := (Spatial.fixed (x := actual.point) y).mul (priceTracks true)
  exact ((tyTracks.mul t).mul t).mul ((a.mul actualRows.2.1).add
    ((priceTracks false).mul actualRows.2.2))

theorem hJet : Spatial.Tracks actual.point jH (fun x ↦ baseH (T x) (Y x)) :=
  (Spatial.size actualFits.t).div coupledTracks shapeGuard

def childDen := flat (at20 solve31.du)
def jShiftU := flat tw * flat actualSite.red.u / childDen
def jShiftQ := flat (at20 solve31.a) / childDen
def jShiftJ :=
  let t := flat tw
  let a := flat (at20 solve31.a)
  let u₀ := flat actualSite.red.u
  let z := flat (at20 rows31.zs)
  let x := flat xw
  let e := flat (at20 rows31.ze)
  (t * ((a*z + t*(x * flat (at20 solve31.q) + e)) * jShiftU +
    t*(u₀*x - (u₀*z + flat (at20 rows31.cs))) * jShiftQ) +
    flat (at20 solve31.single) * (t*jShiftQ + t*(x+t*e)*jShiftU)) / childDen

theorem childGuard : 0 < childDen.v.lo := by decide +kernel

theorem shiftUJet : Spatial.Tracks actual.point jShiftU (fun x ↦ shiftU (T x)) :=
  ((Spatial.size actualFits.t).mul actualFits.baseU.lift).div
    (clockOnly (solved31 atClock).du) childGuard

theorem shiftQJet : Spatial.Tracks actual.point jShiftQ (fun x ↦ shiftQ (T x)) :=
  (clockOnly (solved31 atClock).a).div (clockOnly (solved31 atClock).du) childGuard

theorem shiftJJet : Spatial.Tracks actual.point jShiftJ (fun x ↦ shiftJ (T x)) := by
  have t : Spatial.Tracks actual.point (flat tw) T := Spatial.size actualFits.t
  have d := solved31 atClock
  have r := (sources31 atClock).2
  have u₀ : Spatial.Tracks actual.point (flat actualSite.red.u) (fun p ↦ u (T p)) :=
    actualFits.baseU.lift
  have z := clockOnly r.zs
  have x := Spatial.fixed (x := actual.point) fixed20
  have e := clockOnly r.ze
  have a := ((clockOnly d.a).mul z).add (t.mul ((x.mul (clockOnly d.q)).add e))
  have b := t.mul ((u₀.mul x).sub ((u₀.mul z).add (clockOnly r.cs)))
  have c := (t.mul shiftQJet).add ((t.mul (x.add (t.mul e))).mul shiftUJet)
  dsimp only [jShiftJ,childDen,shiftJ]
  exact ((t.mul ((a.mul shiftUJet).add (b.mul shiftQJet))).add
    ((clockOnly d.single).mul c)).div (clockOnly d.du) childGuard

end
end Domino.Motif.Eight.Trajectory
