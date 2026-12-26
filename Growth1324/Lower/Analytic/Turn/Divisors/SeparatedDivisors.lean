module

public import Growth1324.Lower.Analytic.Turn.Divisors.FeedbackResponse

/-! # Separated positive divisor intervals for both feedback choices -/
@[expose] public section
namespace Domino.Motif.Eight.BlockDiv
open Station
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

open Spatial WideTime

def dtCell := tBox.v*(iW.v*(Compact.Cell.one+sBox.v)+sBox.v*hW.v*cB.v/xW.v)
def pairCell := tBox.v*(oW.v*(Compact.Cell.one+sBox.v)+sBox.v*bW.v*dB.v/xW.v)
def lastCell := tBox.v*(aW.v+sBox.v*mB.v)+tBox.v*(yB.v*dtCell+pairCell)
def csCell := xW.v*tBox.v*(Compact.Cell.one+Compact.Cell.one/sBox.v)
def hCell := Compact.Cell.one-tBox.v*(Compact.Cell.one+ellB.v*sBox.v)-tBox.v*lastCell

def divisorBox (r : Grid) :=
  let f := solved r
  hCell-csCell-(f.val+lastCell*f.l+dtCell*f.tree+pairCell*f.ll)

theorem markerPos : 0 < sBox.v.lo := by
  decide +kernel

variable {x : Point} {i : Option ℕ} {r : Grid}

theorem divisorBound (h : x ∈ wide)
    (f : Covers (solved r) ((frozenBlock i x).solve zeroSix 1)) :
    Bound (divisorBox r) ((frozenBlock i x).divisor x.1) := by
  have s := (coords h).1.val
  have t := (coords h).2.1.val
  have X := (xC (x := x)).val
  have y := (yC (x := x)).val
  have c := (cC (x := x)).val
  have d := (dC (x := x)).val
  have dt := t.mul (((iC (x := x)).val.mul (oneBound.add s)).add
    (((s.mul (hC (x := x)).val).mul c).div X xPos))
  have dp := t.mul (((oC (x := x)).val.mul (oneBound.add s)).add
    (((s.mul (bC (x := x)).val).mul d).div X xPos))
  have dl := (t.mul ((aC (x := x)).val.add (s.mul (mC (x := x)).val))).add
    (t.mul ((y.mul dt).add dp))
  have cs := (X.mul t).mul (oneBound.add (oneBound.div s markerPos))
  have H := (oneBound.sub (t.mul (oneBound.add ((ellC (x := x)).val.mul s)))).sub (t.mul dl)
  exact (H.sub cs).sub (((f.val.add (dl.mul f.l)).add (dt.mul f.tree)).add (dp.mul f.ll))

def cutResult : Grid := ⟨98068935963, 98068935987, true⟩
def fullResult : Grid := ⟨53906627348, 53906627381, true⟩

theorem cutExact : divisorBox off = cutResult := by
  decide +kernel

theorem feedExact : divisorBox feed = fullResult := by
  decide +kernel

theorem enclosures (h : x ∈ wide) (n : ℕ) :
    Bound cutResult ((frozenBlock (some n) x).divisor x.1) ∧
    Bound fullResult ((frozenBlock none x).divisor x.1) := by
  rw [← cutExact, ← feedExact]
  exact ⟨divisorBound h (cutSolve h n),divisorBound h (fullSolve h)⟩

/-- Distinct ranges rule out interchanging the feedback indices. -/
theorem ranges (h : x ∈ wide) (n : ℕ) :
    9/100 < (frozenBlock (some n) x).divisor x.1 ∧
    (frozenBlock (some n) x).divisor x.1 < 10/100 ∧
    5/100 < (frozenBlock none x).divisor x.1 ∧ (frozenBlock none x).divisor x.1 < 6/100 := by
  have a := (enclosures h n).1.mem
  have b := (enclosures h n).2.mem
  norm_num [Compact.Cell.Holds, Compact.scale, cutResult, fullResult] at a b
  exact ⟨by linarith only [a.1], by linarith only [a.2],
    by linarith only [b.1], by linarith only [b.2]⟩

theorem blocks : BlockChecks8 := by
  exact ⟨fun _ h ↦ lt_trans (by norm_num) (ranges h 0).1,
    fun _ h ↦ lt_trans (by norm_num) (ranges h 0).2.2.1⟩

theorem rejectSwap (h : x ∈ wide) (n : ℕ) :
    ¬ (frozenBlock (some n) x).divisor x.1 ≤ (frozenBlock none x).divisor x.1 := by
  exact not_le.mpr ((ranges h n).2.2.2.trans (lt_trans (by norm_num) (ranges h n).1))

theorem rejectBadInputs :
    (solved {feed with ok := false}).val.ok = false ∧
    (solved ⟨2000000000000,2000000000000,true⟩).l.ok = false ∧
    (divisorBox off).lo > (divisorBox feed).hi := by
  decide +kernel

end Domino.Motif.Eight.BlockDiv
