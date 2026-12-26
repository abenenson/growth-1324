module

public import Growth1324.Lower.Markers.Response.WideDenominator

/-! # Certified total, tree and pair entries in the signed table -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory
open Station Set
noncomputable section

open Spatial
set_option maxHeartbeats 550000
set_option maxRecDepth 2048

structure Triple20 where
  v : LogCell
  s : LogCell
  y : LogCell
  deriving DecidableEq

def atSlot (i : Fin 6) (a : Triple20) :=
  Bound a.v (coefficient i actual.point) ∧
  Bound a.s (part true (coefficient i) actual.point) ∧
  Bound a.y (part false (coefficient i) actual.point)

def readFirst (j : Spatial.Jet 20) : Triple20 := ⟨j.v,j.s,j.z⟩

def treeEntry : Triple20 :=
  ⟨⟨9698695660446238069,9698695660446238080,true⟩,
   ⟨17560667472111644454,17560667472111644487,true⟩,
   ⟨6259878235172486410,6259878235172486418,true⟩⟩

def pairEntry : Triple20 :=
  ⟨⟨5422287620625395865,5422287620625395874,true⟩,
   ⟨9348844683055435173,9348844683055435201,true⟩,
   ⟨3499734546741763499,3499734546741763505,true⟩⟩

theorem treeRead : readFirst (jShape true) = treeEntry := by
  decide +kernel

theorem pairRead : readFirst (jShape false) = pairEntry := by
  decide +kernel

theorem shapeSlot (i : Bool) : atSlot (tailIndex i) (readFirst (jShape i)) := by
  have h := shapeTracks i
  exact ⟨h.val,h.first true,h.first false⟩

theorem treeSlot : atSlot 4 treeEntry := by
  rw [← treeRead]
  exact shapeSlot true

theorem pairSlot : atSlot 5 pairEntry := by
  rw [← pairRead]
  exact shapeSlot false

def complete6 (a b c : Triple20) : Fin 6 → Triple20 :=
  ![a,b,⟨totalV,totalS,totalY⟩,c,treeEntry,pairEntry]

def completed (a b c : Triple20) : Factors 8 :=
  ⟨fun i ↦ (complete6 a b c i).v, fun i ↦ (complete6 a b c i).s,
    fun i ↦ (complete6 a b c i).y⟩

theorem fillFactors {a b c : Triple20} (e : atSlot 0 a) (s : atSlot 1 b) (l : atSlot 3 c) :
    FactorFacts (completed a b c) := by
  have h (i : Fin 6) : atSlot i (complete6 a b c i) := by
    fin_cases i
    · exact e
    · exact s
    · exact totalSlots
    · exact l
    · exact treeSlot
    exact pairSlot
  exact ⟨fun i ↦ (h i).1,fun i ↦ (h i).2.1,fun i ↦ (h i).2.2⟩

theorem tailControls :
    treeEntry ≠ pairEntry ∧ treeEntry.s ≠ treeEntry.y ∧
    totalS ≠ totalD ∧ passes (totalS + rescaleSpeed 8 * totalY) = true ∧
    passes (treeEntry.s + rescaleSpeed 8 * treeEntry.y) = true ∧
    passes (pairEntry.s + rescaleSpeed 8 * pairEntry.y) = true := by
  decide +kernel

end
end Domino.Motif.Eight.Trajectory
