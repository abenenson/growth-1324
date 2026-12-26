module

public import Growth1324.Lower.Analytic.Turn.Time.TimeLeaf

/-! # Time and mixed derivatives of the compact real kernel -/
@[expose] public section
namespace Domino.Motif.Eight.WideTime
open Station
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

open Spatial Filter Topology
variable {x : Point}

def treeRate : Box :=
  ⟨⟨40478812175, 40478812176, true⟩,
   ⟨17469191875, 17469191876, true⟩,
   ⟨228591620269, 228591620271, true⟩,
   ⟨98651878871, 98651878872, true⟩⟩

theorem treeRateExact : tBox*(iW+sBox*(iW+hW*cB/xW)) = treeRate := by
  decide +kernel

def pairRate : Box :=
  ⟨⟨22630647443, 22630647445, true⟩,
   ⟨7809693080, 7809693081, true⟩,
   ⟨127799608953, 127799608955, true⟩,
   ⟨44102835512, 44102835513, true⟩⟩

theorem pairRateExact : tBox*(oW+sBox*(oW+bW*dB/xW)) = pairRate := by
  decide +kernel

def topB : Box :=
  ⟨⟨24248345103, 24248345110, true⟩,
   ⟨9739077190, 9739077196, true⟩,
   ⟨324769929088, 324769929174, true⟩,
   ⟨135002670290, 135002670353, true⟩⟩

theorem topBExact :
    leafB*(pzB*(yB*treeRate+pairRate)+pairRate*(singleB+crossB*zsB))+
      crossB*tBox*tBox*(yB*treeRate*treeB+pairRate*pairB) = topB := by
  decide +kernel

theorem crown (h : x ∈ wide) : Cert x topB LeafTop.realTop := by
  obtain ⟨s,t,z⟩ := coords h
  obtain ⟨p,_,j⟩ := solve h
  obtain ⟨_,_,tr,pr⟩ := branches h
  have U : Cert x treeRate (fun y ↦ Short.dTree (S y) (T y)) := by
    rw [← treeRateExact]
    exact t.mul (iC.add (s.mul (iC.add ((hC.mul cC).div xC xPos))))
  have W : Cert x pairRate (fun y ↦ Short.dPair (S y) (T y)) := by
    rw [← pairRateExact]
    exact t.mul (oC.add (s.mul (oC.add ((bC.mul dC).div xC xPos))))
  have yU := yC.mul U
  have c := t.mul z
  have b := (p.mul (yU.add W)).add (W.mul (j.add (c.mul (rows h).2.2.1)))
  have e := ((c.mul t).mul t).mul ((yU.mul tr).add (W.mul pr))
  rw [← topBExact]
  exact ((leaf h).2.mul b).add e

def leftRate := tBox*(aW+sBox*mB)
def rightRate := unitBox-tBox*(unitBox+ellB*sBox)

def kernelB : Box :=
  ⟨⟨-249826744840, -249826744801, true⟩,
   ⟨344525499680, 344525499700, true⟩,
   ⟨9617170117859, 9617170118259, true⟩,
   ⟨2370235780398, 2370235780631, true⟩⟩

theorem kernelBExact :
    unitBox+crossB*freeB+leftRate*leafB+tBox*topB/freeDen-rightRate*zBox = kernelB := by
  decide +kernel

/-- The compact expression with the actual independent time variable. -/
theorem kernel (h : x ∈ wide) : Cert x kernelB Short.explicitK := by
  obtain ⟨s,t,z⟩ := coords h
  obtain ⟨f,l⟩ := leaf h
  have A := t.mul (aC.add (s.mul mC))
  have H := unitC.sub (t.mul (unitC.add (ellC.mul s)))
  have U := (t.mul (crown h)).div (solve h).2.1 guards.2.2.2
  rw [← kernelBExact]
  exact (((unitC.add ((t.mul z).mul f)).add (A.mul l)).add U).sub (H.mul z)

/-- Both derivative orders transfer through the original kernel germ. -/
theorem original (h : x ∈ wide) : Cert x kernelB kernel8 := by
  exact (kernel h).transfer (Short.explicitGerm (Short.wide_region h)).symm

end Domino.Motif.Eight.WideTime
