module

public import Growth1324.Lower.Analytic.Turn.Divisors.CoordinateSolves

/-! # Feedback response to zero source and unit variation -/
@[expose] public section
namespace Domino.Motif.Eight.BlockDiv
open Station
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

open Spatial WideTime

/-- The first two coordinates vanish. The singleton coefficient still occurs in ll. -/
noncomputable def response (m : Block) : Six :=
  let d := m.den m.R.val
  let l := (m.t*m.coeff Six.empty + m.coeff Six.l)/d
  let w := l + m.t
  ⟨0, 0, m.coeff Six.val/m.valDen, l, (m.t*chosen.y*w*m.coeff Six.empty+m.coeff Six.tree)/d,
    (m.t*w*m.coeff Six.empty+w*m.coeff Six.single+m.coeff Six.ll)/d⟩

theorem response_eq (m : Block) : m.solve zeroSix 1 = response m := by
  simp [Block.solve, Block.empty, Block.single, Block.ke, Block.kj, Block.valPart,
    Block.lastPart, Block.treePart, Block.twoPart, zeroSix, response]

def Qscaled := Qrow.scale tBox.v
def Zscaled := lastRow.scale tBox.v
def coeff (r : Grid) := Qscaled.plus (Zscaled.scale r)
def valDen (r : Grid) := Compact.Cell.one-r*xW.v
def mainDen (r : Grid) := Compact.Cell.one-Qscaled.empty-r*(xW.v+Zscaled.empty)

def solved (r : Grid) : Row :=
  let f := coeff r
  let t := tBox.v
  let d := mainDen r
  let l := (t*f.empty+f.l)/d
  let w := l+t
  ⟨.zero,.zero,f.val/valDen r,l,(t*yB.v*w*f.empty+f.tree)/d,
    (t*w*f.empty+w*f.single+f.ll)/d⟩

variable {i : Option ℕ} {x : Point} {r : Grid}

theorem solveCover (h : x ∈ wide) (u : Bound r (frozenBlock i x).R.val)
    (a : 0 < (valDen r).lo) (b : 0 < (mainDen r).lo) :
    Covers (solved r) ((frozenBlock i x).solve zeroSix 1) := by
  rw [response_eq]
  have t := (coords h).2.1.val
  have X := (xC (x := x)).val
  have y := (yC (x := x)).val
  have q := (full h).scale t
  have z := (sources h).1.scale t
  have c := q.plus (z.scale u)
  have D := (oneBound.sub q.empty).sub (u.mul (X.add z.empty))
  have V := oneBound.sub (u.mul X)
  have l := ((t.mul c.empty).add c.l).div D b
  have w := l.add t
  exact ⟨zeroBound,zeroBound,c.val.div V a,l,
    ((((t.mul y).mul w).mul c.empty).add c.tree).div D b,
    ((((t.mul w).mul c.empty).add (w.mul c.single)).add c.ll).div D b⟩

def off : Grid := .zero
def feed := tBox.v*pureB.v

theorem gates : 0 < (valDen off).lo ∧ 0 < (mainDen off).lo ∧
    0 < (valDen feed).lo ∧ 0 < (mainDen feed).lo := by
  decide +kernel

theorem cutSolve (h : x ∈ wide) (n : ℕ) :
    Covers (solved off) ((frozenBlock (some n) x).solve zeroSix 1) := by
  exact solveCover h zeroBound gates.1 gates.2.1

theorem fullSolve (h : x ∈ wide) :
    Covers (solved feed) ((frozenBlock none x).solve zeroSix 1) := by
  exact solveCover h ((coords h).2.1.val.mul (cutCert h).1.val) gates.2.2.1 gates.2.2.2

end Domino.Motif.Eight.BlockDiv
