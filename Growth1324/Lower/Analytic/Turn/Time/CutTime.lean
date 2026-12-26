module

public import Growth1324.Lower.Analytic.Turn.Time.VaryingPivot

/-! # Differentiate both red slopes inside the marked cut -/
@[expose] public section
namespace Domino.Motif.Eight.WideTime
open Station
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

open Spatial Filter Topology
variable {x : Point}

def dlB := mB+twoW*tBox*n₂B
def dbB := xW*tBox*(twoW*lowerB+tBox*dlB)
def dUpperB := -(unitBox+xW+twoW*tBox*aW+threeW*(tBox*tBox)*nB)
def wB := unitBox+tBox*xW*vB

def dvB : Box :=
  ⟨⟨5075021029363, 5075021029500, true⟩,
   .zero,
   ⟨45844743272793, 45844743274916, true⟩,
   .zero⟩

theorem dvBExact : vB*(dbB*vB-dUpperB)/rhoB = dvB := by
  decide +kernel

def duB : Box :=
  ⟨⟨2386045721374, 2386045721489, true⟩,
   .zero,
   ⟨17278062868637, 17278062870674, true⟩,
   .zero⟩

theorem duBExact : (dvB-xW*vB*vB)/(wB*wB) = duB := by
  decide +kernel

def dkB : Box :=
  ⟨⟨1792662750561, 1792662750599, true⟩,
   .zero,
   ⟨13979899644699, 13979899645238, true⟩,
   .zero⟩

theorem dkBExact : (lowerB+tBox*dlB)*vB+tBox*lowerB*dvB = dkB := by
  decide +kernel

def gapB : Box :=
  ⟨⟨904676876442, 904676876447, true⟩,
   ⟨-195539372265, -195539372258, true⟩,
   ⟨-873901817797, -873901817763, true⟩,
   ⟨-1792662750613, -1792662750549, true⟩⟩

theorem gapBExact : unitBox-kB*sBox = gapB := by
  decide +kernel

def pureB : Box :=
  ⟨⟨1401682580486, 1401682580524, true⟩,
   ⟨302963565255, 302963565278, true⟩,
   ⟨3991456806674, 3991456807036, true⟩,
   ⟨3932886549357, 3932886549700, true⟩⟩

theorem pureBExact : uB/gapB = pureB := by
  decide +kernel

def cutB : Box :=
  ⟨⟨2108486400308, 2108486400391, true⟩,
   ⟨999395813085, 999395813164, true⟩,
   ⟨14600183089657, 14600183090989, true⟩,
   ⟨17682356153610, 17682356155283, true⟩⟩

theorem cutBExact :
    (uB+tBox*duB+tBox*uB*dkB*sBox/gapB)/gapB = cutB := by
  decide +kernel

theorem redGuards : 0 < rhoB.v.lo ∧ 0 < (wB*wB).v.lo ∧ 0 < gapB.v.lo := by
  decide +kernel

/-- The time entries here enclose the second derivatives of u and k. -/
theorem activeSlopes (h : x ∈ wide) :
    Cert x duB (fun y ↦ Short.du (T y)) ∧ Cert x dkB (fun y ↦ Short.dk (T y)) := by
  have t := (coords h).2.1
  have v₀ := (redInputs h).1
  have L := lowerC h
  have w₀ := unitC.add ((t.mul xC).mul v₀)
  have dl := mC.add ((twoC.mul t).mul n₂C)
  have db := (xC.mul t).mul ((twoC.mul L).add (t.mul dl))
  have dU := (((unitC.add xC).add ((twoC.mul t).mul aC)).add
    ((threeC.mul (t.mul t)).mul nC)).neg
  have dv : Cert x dvB (fun y ↦ Short.dv (T y)) := by
    rw [← dvBExact]
    exact (v₀.mul ((db.mul v₀).sub dU)).div (rhoC h) redGuards.1
  rw [← duBExact, ← dkBExact]
  exact ⟨(dv.sub ((xC.mul v₀).mul v₀)).div (w₀.mul w₀) redGuards.2.1,
    ((L.add (t.mul dl)).mul v₀).add ((t.mul L).mul dv)⟩

theorem cutCert (h : x ∈ wide) :
    Cert x pureB (fun y ↦ pureValue (S y) (T y)) ∧
    Cert x cutB (fun y ↦ Short.redCut (S y) (T y)) := by
  obtain ⟨s,t,_⟩ := coords h
  obtain ⟨_,u₀,k₀⟩ := redInputs h
  obtain ⟨du,dk⟩ := activeSlopes h
  have gap := unitC.sub (k₀.mul s)
  rw [gapBExact] at gap
  have d := redGuards.2.2
  rw [← pureBExact, ← cutBExact]
  exact ⟨u₀.div gap d, ((u₀.add (t.mul du)).add
    ((((t.mul u₀).mul dk).mul s).div gap d)).div gap d⟩

/-- The same value at fixed time does not license freezing the derivative inputs. -/
theorem cutControls :
    ((uB+tBox*fixedBox duB.v+tBox*uB*fixedBox dkB.v*sBox/gapB)/gapB).t ≠ cutB.t ∧
    ((uB+tBox*fixedBox duB.v+tBox*uB*fixedBox dkB.v*sBox/gapB)/gapB).m ≠ cutB.m ∧
    (uB/{gapB with v := .zero}).m.ok = false := by
  decide +kernel

end Domino.Motif.Eight.WideTime
