module

public import Growth1324.Lower.Analytic.Turn.Divisors.ConcreteSources

/-! # Guarded coordinate solves and the full block input -/
@[expose] public section
namespace Domino.Motif.Eight.BlockDiv
open Station
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

open Spatial WideTime

def rhs (b a c : Grid) := tBox.v*(b*a+c)
def solveABox (b r w : Grid) := (simple b*r+tBox.v*b*w)/coupled b
def solveQBox (b r w : Grid) :=
  ((Compact.Cell.one-tBox.v*baseQ)*w+tBox.v*(xW.v*baseQ+lastRow.empty)*r)/coupled b

noncomputable def lastAt (x : Point) := lastSix (S x) (T x)
noncomputable def wholeAt (x : Point) := wholeSix (S x) (T x)
noncomputable def qAt (x : Point) := q0 (T x) (u (T x)) (lastAt x) (wholeAt x)

variable {x : Point} {b r w : Grid} {v l k : ℝ}

theorem coupledBound (h : x ∈ wide) (d : Bound b v) :
    Bound (coupled b) (coupledDen (T x) v (qAt x) (lastAt x).empty) := by
  have q := (quotients h).1
  have t := (coords h).2.1.val
  exact ((oneBound.sub (t.mul q)).mul (simpleBound h d)).sub
    (((t.mul d).mul t).mul (((xC (x := x)).val.mul q).add (sources h).1.empty))

theorem solveABound (h : x ∈ wide) (d : Bound b v) (a : Bound r l) (e : Bound w k)
    (g : 0 < (coupled b).lo) :
    Bound (solveABox b r w) (solveA (T x) v (qAt x) (lastAt x).empty l k) := by
  have t := (coords h).2.1.val
  exact (((simpleBound h d).mul a).add ((t.mul d).mul e)).div (coupledBound h d) g

theorem solveQBound (h : x ∈ wide) (d : Bound b v) (a : Bound r l) (e : Bound w k)
    (g : 0 < (coupled b).lo) :
    Bound (solveQBox b r w) (solveQ (T x) v (qAt x) (lastAt x).empty l k) := by
  have q := (quotients h).1
  have t := (coords h).2.1.val
  exact (((oneBound.sub (t.mul q)).mul e).add
    ((t.mul (((xC (x := x)).val.mul q).add (sources h).1.empty)).mul a)).div
      (coupledBound h d) g

def jA : Grid := ⟨299368043659, 299368043679, true⟩
def jQ : Grid := ⟨51360492382, 51360492392, true⟩
def lastA : Grid := ⟨643981960026, 643981960062, true⟩
def treeA : Grid := ⟨123962734937, 123962734959, true⟩
def twoA : Grid := ⟨173870818434, 173870818465, true⟩
def jRhs := rhs uB.v lastRow.single wholeRow.single

theorem solveExact :
    solveABox uB.v (tBox.v*uB.v) jRhs = jA ∧
    solveQBox uB.v (tBox.v*uB.v) jRhs = jQ ∧
    solveABox zBox.v (tBox.v*zBox.v) (rhs zBox.v lastRow.l wholeRow.l) = lastA ∧
    solveABox zBox.v (tBox.v*yB.v*lastA) (rhs zBox.v lastRow.tree wholeRow.tree) = treeA ∧
    solveABox zBox.v (tBox.v*lastA*jQ+tBox.v*lastA)
      (tBox.v*(lastA*(xW.v*jQ+lastRow.single)+zBox.v*lastRow.ll+wholeRow.ll)) = twoA := by
  decide +kernel

def Wrow : Row :=
  ⟨⟨1268069818685, 1268069818711, true⟩,
   ⟨74819304923, 74819304949, true⟩,
   ⟨1648377572400, 1648377572413, true⟩,
   ⟨192879786233, 192879786273, true⟩,
   ⟨36713956020, 36713956050, true⟩,
   ⟨59835033679, 59835033718, true⟩⟩

theorem completeExact :
    (⟨uB.v,jA-tBox.v*uB.v,Compact.Cell.one+tBox.v*(zBox.v*freeQ),lastA-tBox.v*zBox.v,
      treeA-tBox.v*yB.v*lastA,twoA-tBox.v*lastA⟩ : Row) = Wrow := by
  decide +kernel

theorem complete (h : x ∈ wide) : Covers Wrow (fullW x) := by
  obtain ⟨a,b⟩ := sources h
  have t := (coords h).2.1.val
  have z := (coords h).2.2.val
  have e := (redInputs h).2.1.val
  have y := (yC (x := x)).val
  have X := (xC (x := x)).val
  obtain ⟨ea,ej,el,et,ed⟩ := solveExact
  have R := t.mul ((e.mul a.single).add b.single)
  have aj := solveABound h e (t.mul e) R positive.2.2.1
  have j := solveQBound h e (t.mul e) R positive.2.2.1
  erw [ea] at aj
  erw [ej] at j
  have D := positive.2.2.2
  have L := solveABound h z (t.mul z) (t.mul ((z.mul a.l).add b.l)) D
  erw [el] at L
  have U := solveABound h z ((t.mul y).mul L) (t.mul ((z.mul a.tree).add b.tree)) D
  erw [et] at U
  have d := solveABound h z (((t.mul L).mul j).add (t.mul L))
    (t.mul (((L.mul ((X.mul j).add a.single)).add (z.mul a.ll)).add b.ll)) D
  erw [ed] at d
  rw [← completeExact]
  exact ⟨e,aj.sub (t.mul e),oneBound.add (t.mul (z.mul (quotients h).2)),
    L.sub (t.mul z),U.sub ((t.mul y).mul L),d.sub (t.mul L)⟩

def Qrow : Row :=
  ⟨⟨1193815739996, 1193815740020, true⟩,
   ⟨51360492374, 51360492398, true⟩,
   ⟨1437318660990, 1437318661007, true⟩,
   ⟨125785409119, 125785409156, true⟩,
   ⟨23294606528, 23294606556, true⟩,
   ⟨38177222247, 38177222284, true⟩⟩

theorem fullExact :
    (Wrow.scale xW.v).plus ((((Wrow.restore zBox.v).cat lastRow).plus wholeRow).start
      (Compact.Cell.one-xW.v) tBox.v) = Qrow := by
  decide +kernel

theorem full (h : x ∈ wide) : Covers Qrow (fullQ x) := by
  obtain ⟨a,b⟩ := sources h
  have t := (coords h).2.1.val
  have z := (coords h).2.2.val
  have X := (xC (x := x)).val
  have W := complete h
  rw [← fullExact]
  exact (W.scale X).plus ((((W.restore z t).cat a).plus b).start (oneBound.sub X) t)

end Domino.Motif.Eight.BlockDiv
