module

public import Growth1324.Lower.Analytic.Turn.Time.TimeSolve
public import Growth1324.Lower.Analytic.Turn.Leaf.LeafAssembly

/-! # Free source expressions and shared leaf with an active clock -/
@[expose] public section
namespace Domino.Motif.Eight.WideTime
open Station
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

open Spatial Filter Topology
variable {x : Point}

def alphaB := aW+a₁*zBox
def lamB := b₀+b₁*zBox
def muB := c₀+c₁*zBox
def incB := (lamB+muB)*pureB

def valueB : Box :=
  ⟨⟨345519212378, 345519212436, true⟩,
   ⟨91794386290, 91794386319, true⟩,
   ⟨1128108756111, 1128108756503, true⟩,
   ⟨1368179699534, 1368179699968, true⟩⟩

theorem valueBExact : (alphaB+lamB*pureB)*pureB+muB*cutB = valueB := by
  decide +kernel

def lastB : Box :=
  ⟨⟨396028233308, 396028233389, true⟩,
   ⟨102711546331, 102711546366, true⟩,
   ⟨1499835436984, 1499835437474, true⟩,
   ⟨1559157685952, 1559157686466, true⟩⟩

theorem lastBExact : valueB+incB = lastB := by
  decide +kernel

def treeB : Box :=
  ⟨⟨417353434895, 417353434987, true⟩,
   ⟨107320834619, 107320834658, true⟩,
   ⟨1652417621954, 1652417622491, true⟩,
   ⟨1638846673800, 1638846674352, true⟩⟩

theorem treeBExact : lastB+muB*pureB = treeB := by
  decide +kernel

def pairB : Box :=
  ⟨⟨446537254238, 446537254342, true⟩,
   ⟨113628706372, 113628706413, true⟩,
   ⟨1871562117857, 1871562118445, true⟩,
   ⟨1750135672370, 1750135672964, true⟩⟩

theorem pairBExact : lastB+incB = pairB := by
  decide +kernel

theorem branches (h : x ∈ wide) :
    Cert x valueB (LeafTop.atCuts Short.value) ∧ Cert x lastB (LeafTop.atCuts Short.last) ∧
    Cert x treeB (LeafTop.atCuts Short.tree) ∧ Cert x pairB (LeafTop.atCuts Short.pair) := by
  obtain ⟨R,W⟩ := cutCert h
  obtain ⟨b,c,d,e,f⟩ := factors h
  have z := (coords h).2.2
  have a := aC.add (d.mul z)
  have l := b.add (e.mul z)
  have m := c.add (f.mul z)
  have inc := (l.add m).mul R
  have v : Cert x valueB (LeafTop.atCuts Short.value) := by
    rw [← valueBExact]
    exact ((a.add (l.mul R)).mul R).add (m.mul W)
  have j : Cert x lastB (LeafTop.atCuts Short.last) := by
    rw [← lastBExact]
    exact v.add inc
  rw [← treeBExact, ← pairBExact]
  exact ⟨v,j,j.add (m.mul R),j.add inc⟩

def crossB := tBox*zBox

def freeB : Box :=
  ⟨⟨1437318660985, 1437318661016, true⟩,
   ⟨24178930466, 24178930477, true⟩,
   ⟨3970681413587, 3970681413909, true⟩,
   ⟨563489023984, 563489024184, true⟩⟩

theorem freeBExact : (unitBox+tBox*(jW*zBox+valueB))/pzB = freeB := by
  decide +kernel

def leafB : Box :=
  ⟨⟨643981960026, 643981960058, true⟩,
   ⟨3029230223, 3029230226, true⟩,
   ⟨6248796282535, 6248796283155, true⟩,
   ⟨116950081720, 116950081780, true⟩⟩

theorem leafBExact : crossB/freeDen*(pzB+tBox*tBox*lastB) = leafB := by
  decide +kernel

theorem leaf (h : x ∈ wide) :
    Cert x freeB (LeafTop.atCuts Short.f) ∧ Cert x leafB (LeafTop.atCuts Short.ellRow) := by
  obtain ⟨_,t,z⟩ := coords h
  obtain ⟨v,j,_⟩ := branches h
  obtain ⟨p,d,_⟩ := solve h
  rw [← freeBExact, ← leafBExact]
  exact ⟨(unitC.add (t.mul ((jC.mul z).add v))).div p guards.2.1,
    ((t.mul z).div d guards.2.2.2).mul (p.add ((t.mul t).mul j))⟩

end Domino.Motif.Eight.WideTime
