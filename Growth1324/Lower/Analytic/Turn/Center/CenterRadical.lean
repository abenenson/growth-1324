module

public import Growth1324.Lower.Analytic.Turn.Leaf.PredecessorProgram

/-! # Exact center coordinates and the positive radical on a 42-place grid -/
@[expose] public section
namespace Domino.Motif.Eight.CenterJet
open Station SourceBox Spatial
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

abbrev Grid := Compact.Cell 42

def sc : Grid := .constant 487488133223815011632123988959014409018290
def tc : Grid := .constant 177079160328087554279719614276795917429311
def zc : Grid := .constant 2547460542245620721011674761190021122906229

theorem region : Station.center ∈ Short.region := by
  norm_num [Short.region, Station.center]

theorem coordinates :
    Bound sc (S Station.center) ∧ Bound tc (T Station.center) ∧ Bound zc (Y Station.center) := by
  refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩ <;>
    norm_num [Compact.Cell.Holds, Compact.scale, sc, tc, zc, Compact.Cell.constant,
      Station.center, S, T, Y]

def Xc := wt 42 7265
def yc := Xc + wt 42 (-2104) + wt 42 2490
def cc := Xc + wt 42 (-1581) + wt 42 1805
def dc := Xc + wt 42 (-2104) + wt 42 1063
def mc := wt 42 2490 + wt 42 (-1581)*yc/Xc
def nc := wt 42 1805*yc + wt 42 1063
def nc₂ := nc + (wt 42 (-794)*cc*yc + wt 42 (-726)*dc)/Xc
def lowL : Grid := ⟨728751024967778332801137148996642434472787,728751024967778332801137148996642434472790,true⟩
def highU : Grid := ⟨685107852308230485720386190997153439722483,685107852308230485720386190997153439722485,true⟩
def delta : Grid := ⟨402966406075889853863191748407042645760438,402966406075889853863191748407042645760454,true⟩
def root : Grid := ⟨634796350080787605234863993190460548240463,634796350080787605234863993190460548240476,true⟩

theorem coeffs : Bound Xc chosen.x ∧ Bound mc chosen.m ∧ Bound nc Short.n ∧
    Bound nc₂ Short.n₂ := by
  have d : 4 ≤ 42 := by decide
  have X := (xTracks (x := Station.center) d).val
  have j := (jTracks (x := Station.center) d).val
  have a := (aTracks (x := Station.center) d).val
  have e := (eTracks (x := Station.center) d).val
  have h := (hTracks (x := Station.center) d).val
  have b := (bTracks (x := Station.center) d).val
  have i := (iTracks (x := Station.center) d).val
  have o := (oTracks (x := Station.center) d).val
  have y := (X.add j).add a
  have c := (X.add e).add i
  have q := (X.add j).add o
  have n := (i.mul y).add o
  have pos := LeafTop.weightPos 42
  exact ⟨X, a.add ((e.mul y).div X pos), n, n.add ((((h.mul c).mul y).add (b.mul q)).div X pos)⟩

theorem constants : Bound (wt 42 20000) 2 ∧ Bound (wt 42 30000) 3 ∧ Bound (wt 42 40000) 4 := by
  refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩ <;>
    norm_num [Compact.Cell.Holds, Compact.scale, wt, Compact.Cell.constant]

theorem scalarExact :
    Compact.Cell.one + wt 42 (-2104)/Xc + tc*mc + tc*tc*nc₂ = lowL ∧
    Compact.Cell.one - tc*(Compact.Cell.one+Xc+tc*wt 42 2490+tc*tc*nc) = highU ∧
    highU*highU - wt 42 40000*(tc*tc*Xc*lowL) = delta := by
  decide +kernel

theorem scalarBounds : Bound lowL (chosen.L (T Station.center)) ∧
    Bound highU (chosen.U (T Station.center)) ∧ Bound delta (disc (T Station.center)) := by
  obtain ⟨X, m, n, n₂⟩ := coeffs
  have t := coordinates.2.1
  have a := (aTracks (x := Station.center) (p := 42) (by decide)).val
  have j := (jTracks (x := Station.center) (p := 42) (by decide)).val
  have l : Bound lowL (chosen.L (T Station.center)) := by
    rw [← scalarExact.1, Weights.L, sq]
    exact ((oneBound.add (j.div X (LeafTop.weightPos 42))).add (t.mul m)).add ((t.mul t).mul n₂)
  have u : Bound highU (chosen.U (T Station.center)) := by
    rw [← scalarExact.2.1, Weights.U, sq]
    exact oneBound.sub (t.mul (((oneBound.add X).add (t.mul a)).add ((t.mul t).mul n)))
  refine ⟨l, u, ?_⟩
  rw [← scalarExact.2.2, SharedRed.discOrder]
  exact (u.mul u).sub (constants.2.2.mul (((t.mul t).mul X).mul l))

theorem rootExact : delta.radical root.lo root.hi = root ∧ 0 < root.lo := by
  decide +kernel

theorem radical : 0 < disc (T Station.center) ∧ Bound root (Short.rho (T Station.center)) := by
  have ok : (delta.radical root.lo root.hi).ok = true := by rw [rootExact.1]; rfl
  obtain ⟨pos, h⟩ := scalarBounds.2.2.mem.radical ok
  rw [rootExact.1] at h
  exact ⟨pos, rfl, h⟩

end Domino.Motif.Eight.CenterJet
