module

public import Growth1324.Lower.Analytic.Turn.Divisors.SixRows

/-! # Concrete sources and two guarded value solves -/
@[expose] public section
namespace Domino.Motif.Eight.BlockDiv
open Station
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

open Spatial WideTime

def pureRow := unitRow.restore pureB.v
def leafRow := pureRow.scale tBox.v
def oneRow := leafRow.restore (tBox.v*cutB.v)
def twigRow := ((pureRow.cat leafRow).scale yB.v).start .zero tBox.v

def lastRow : Row :=
  ⟨⟨-234663394837, -234663394834, true⟩,
   ⟨-4800064505, -4800064502, true⟩,
   ⟨-246214264496, -246214264492, true⟩,
   ⟨-7047739190, -7047739187, true⟩,
   ⟨-1002498636, -1002498633, true⟩,
   ⟨-1372986546, -1372986543, true⟩⟩

def wholeRow : Row :=
  ⟨⟨292278244176, 292278244178, true⟩,
   ⟨59420061199, 59420061203, true⟩,
   ⟨436754638048, 436754638066, true⟩,
   ⟨88082184519, 88082184526, true⟩,
   ⟨12566661695, 12566661701, true⟩,
   ⟨17499710686, 17499710693, true⟩⟩

theorem lastExact :
    (((unitRow.scale jW.v).plus (leafRow.scale (eW.v*yB.v))).plus
      (twigRow.scale (hW.v*cB.v))).plus ((oneRow.scale tBox.v).scale (bW.v*dB.v)) =
    lastRow := by
  decide +kernel

theorem wholeExact :
    (pureRow.cat ((unitRow.scale aW.v).plus (leafRow.scale (iW.v*yB.v)))).plus
      (oneRow.cat (unitRow.scale oW.v)) = wholeRow := by
  decide +kernel

variable {x : Point}

/-- The cut coordinate here is the original marked cut. -/
theorem sources (h : x ∈ wide) :
    Covers lastRow (lastSix (S x) (T x)) ∧ Covers wholeRow (wholeSix (S x) (T x)) := by
  have t := (coords h).2.1.val
  obtain ⟨r,w⟩ := cutCert h
  have p := unitCover.restore r.val t
  have l := p.scale t
  have W := w.val
  rw [← Short.redCut_eq (wide_rect h)] at W
  have o := l.restore (t.mul W) t
  have y := (yC (x := x)).val
  have g := ((p.cat l).scale y).start zeroBound t
  rw [← lastExact, ← wholeExact]
  exact ⟨(((unitCover.scale (jC (x := x)).val).plus (l.scale ((eC (x := x)).val.mul y))).plus
    (g.scale ((hC (x := x)).val.mul (cC (x := x)).val))).plus
      ((o.scale t).scale ((bC (x := x)).val.mul (dC (x := x)).val)),
    (p.cat ((unitCover.scale (aC (x := x)).val).plus
      (l.scale ((iC (x := x)).val.mul y)))).plus (o.cat (unitCover.scale (oC (x := x)).val))⟩

def simple (b : Grid) := Compact.Cell.one-tBox.v*b*xW.v
def baseQ : Grid := ⟨1193815740002, 1193815740015, true⟩
def freeQ : Grid := ⟨1437318660989, 1437318661007, true⟩

theorem baseExact :
    (Compact.Cell.one+tBox.v*(uB.v*lastRow.empty+wholeRow.empty))/simple uB.v = baseQ := by
  decide +kernel

theorem freeExact :
    (Compact.Cell.one+tBox.v*(zBox.v*lastRow.val+wholeRow.val))/simple zBox.v = freeQ := by
  decide +kernel

def coupled (b : Grid) :=
  (Compact.Cell.one-tBox.v*baseQ)*simple b-tBox.v*b*tBox.v*(xW.v*baseQ+lastRow.empty)

theorem positive : 0 < (simple uB.v).lo ∧ 0 < (simple zBox.v).lo ∧
    0 < (coupled uB.v).lo ∧ 0 < (coupled zBox.v).lo := by
  decide +kernel

theorem simpleBound {b : Grid} {v : ℝ} (h : x ∈ wide) (d : Bound b v) :
    Bound (simple b) (simpleDen (T x) v) := by
  exact oneBound.sub (((coords h).2.1.val.mul d).mul (xC (x := x)).val)

theorem quotients (h : x ∈ wide) :
    Bound baseQ (q0 (T x) (u (T x)) (lastSix (S x) (T x)) (wholeSix (S x) (T x))) ∧
    Bound freeQ (simpleQ (T x) (Y x) (lastSix (S x) (T x)).val (wholeSix (S x) (T x)).val) := by
  obtain ⟨a,b⟩ := sources h
  obtain ⟨_,t,z⟩ := coords h
  have u₀ := (redInputs h).2.1.val
  rw [← baseExact, ← freeExact]
  exact ⟨(oneBound.add (t.val.mul ((u₀.mul a.empty).add b.empty))).div
    (simpleBound h u₀) positive.1,
    (oneBound.add (t.val.mul ((z.val.mul a.val).add b.val))).div
      (simpleBound h z.val) positive.2.1⟩

end Domino.Motif.Eight.BlockDiv
