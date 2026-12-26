module

public import Growth1324.Lower.Markers.Response.TotalSource

/-! # Certified value and both spatial entries of the total-source coefficient -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory
open Station Set
noncomputable section

open Spatial
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

def mw : LogCell := ⟨48748813322381501163,48748813322381501164,true⟩
def tw : LogCell := ⟨17707916032808755427,17707916032808755428,true⟩
def yw : LogCell := ⟨254746054224562072101,254746054224562072102,true⟩
def xw : LogCell := Compact.Cell.constant 72650000000000000000

theorem input20 {x : Point} (h : x ∈ wide) :
    Bound mw (S x) ∧ Bound tw (T x) ∧ Bound yw (Y x) := by
  obtain ⟨⟨a,b,c⟩,d,e,g⟩ := h
  refine ⟨⟨rfl,?_⟩,⟨rfl,?_⟩,⟨rfl,?_⟩⟩
  · norm_num [Compact.Cell.Holds,Compact.scale,mw,S,left,finish,Station.center] at a d ⊢
    constructor <;> linarith only [a,d]
  · norm_num [Compact.Cell.Holds,Compact.scale,tw,T,tlo,thi,Station.center] at b e ⊢
    constructor <;> linarith only [b,e]
  norm_num [Compact.Cell.Holds,Compact.scale,yw,Y,zlo,zhi,Station.center] at c g ⊢
  constructor <;> linarith only [c,g]

theorem fixed20 : Bound xw chosen.x := by
  exact ⟨rfl,by norm_num [Compact.Cell.Holds,Compact.scale,xw,Compact.Cell.constant,chosen]⟩

def jOne : Spatial.Jet 20 := flat Compact.Cell.one
def jTy := flat tw * coordinate yw false
def jDen := jOne - jTy * flat xw
def jCs := flat xw * flat tw * (jOne + jOne / coordinate mw true)
def jTotal := jTy / jDen / jCs

theorem freeGuards : 0 < mw.lo ∧ 0 < jDen.v.lo ∧ 0 < jCs.v.lo := by
  decide +kernel

theorem freeTracks : Spatial.Tracks actual.point jTotal (coefficient 2) := by
  obtain ⟨s,t,y⟩ := input20 actual.facts.2.1
  have a := Spatial.marker s
  have b := Spatial.size t
  have v := Spatial.free y
  have x := Spatial.fixed (x := actual.point) fixed20
  have o := Spatial.fixed (x := actual.point) (oneBound (p := 20))
  have z := b.mul v
  have l := o.sub (z.mul x)
  have c := (x.mul b).mul (o.add (o.div a freeGuards.1))
  exact ((z.div l freeGuards.2.1).div c freeGuards.2.2).transfer totalGerm

def totalV : LogCell := ⟨170936928313922255107,170936928313922255170,true⟩
def totalS : LogCell := ⟨235731889646452397912,235731889646452398101,true⟩
def totalY : LogCell := ⟨99811811873070203002,99811811873070203051,true⟩

theorem totalRead : jTotal.v = totalV ∧ jTotal.s = totalS ∧ jTotal.z = totalY := by
  decide +kernel

theorem totalSlots :
    Bound totalV (coefficient 2 actual.point) ∧
    Bound totalS (part true (coefficient 2) actual.point) ∧
    Bound totalY (part false (coefficient 2) actual.point) := by
  rw [← totalRead.1,← totalRead.2.1,← totalRead.2.2]
  exact ⟨freeTracks.val,freeTracks.first true,freeTracks.first false⟩

def totalD : LogCell := ⟨586380278080655421053,586380278168489815864,true⟩

theorem totalDirectional :
    Bound totalD (deriv (coefficient 2 ∘ axisLine) actual.marker) := by
  have e : totalS + rescaleSpeed 8 * totalY = totalD := by
    decide +kernel
  rw [(coefficientSpeed 2).deriv,← e]
  exact totalSlots.2.1.add ((scaledSpeed 8).mul totalSlots.2.2)

end
end Domino.Motif.Eight.Trajectory
