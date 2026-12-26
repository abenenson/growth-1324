module

public import Growth1324.Lower.Analytic.Turn.Time.CutTime

/-! # Time dependence of source rows and both solve denominators -/
@[expose] public section
namespace Domino.Motif.Eight.WideTime
open Station
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

open Spatial Filter Topology
variable {x : Point}

def b₀ := tBox*yB*iW
def c₀ := tBox*oW
def a₁ := tBox*eW*yB
def b₁ := tBox*tBox*yB*hW*cB
def c₁ := tBox*tBox*bW*dB
def zeB := jW+a₁+b₁+c₁
def ceB := aW+b₀+c₀
def zsB := tBox*(a₁+twoW*(b₁+c₁))
def csB := tBox*(aW+twoW*(b₀+c₀))

/-- Shared factors for both solve rows and the four spatial expressions. -/
theorem factors (h : x ∈ wide) :
    Cert x b₀ (fun y ↦ Short.b0 (T y)) ∧ Cert x c₀ (fun y ↦ Short.c0 (T y)) ∧
    Cert x a₁ (fun y ↦ Short.a1 (T y)) ∧ Cert x b₁ (fun y ↦ Short.b1 (T y)) ∧
    Cert x c₁ (fun y ↦ Short.c1 (T y)) := by
  have t := (coords h).2.1
  have tt := t.mul t
  exact ⟨(t.mul yC).mul iC, t.mul oC, (t.mul eC).mul yC,
    ((tt.mul yC).mul hC).mul cC, (tt.mul bC).mul dC⟩

theorem rows (h : x ∈ wide) :
    Cert x zeB (fun y ↦ Short.ze (T y)) ∧ Cert x ceB (fun y ↦ Short.ce (T y)) ∧
    Cert x zsB (fun y ↦ Short.zs (T y)) ∧ Cert x csB (fun y ↦ Short.cs (T y)) := by
  obtain ⟨b,c,d,e,f⟩ := factors h
  have t := (coords h).2.1
  exact ⟨((jC.add d).add e).add f, (aC.add b).add c,
    t.mul (d.add (twoC.mul (e.add f))), t.mul (aC.add (twoC.mul (b.add c)))⟩

def puB : Box :=
  ⟨⟨836865341307, 836865341314, true⟩,
   .zero,
   ⟨-1228212757093, -1228212757038, true⟩,
   .zero⟩

theorem puBExact : unitBox-tBox*xW*uB = puB := by
  decide +kernel

def pzB : Box :=
  ⟨⟨672274270737, 672274270743, true⟩,
   .zero,
   ⟨-1850730083942, -1850730083940, true⟩,
   .zero⟩

theorem pzBExact : unitBox-tBox*xW*zBox = pzB := by
  decide +kernel

def qB : Box :=
  ⟨⟨1193815740001, 1193815740018, true⟩,
   .zero,
   ⟨1637925976572, 1637925976733, true⟩,
   .zero⟩

theorem qBExact : (unitBox+tBox*(uB*zeB+ceB))/puB = qB := by
  decide +kernel

def leadB := unitBox-tBox*qB
def tailB := tBox*(xW+tBox*zeB)

def baseDen : Box :=
  ⟨⟨634796350075, 634796350086, true⟩,
   .zero,
   ⟨-2583040146059, -2583040145954, true⟩,
   .zero⟩

theorem baseDenExact : leadB-tailB*uB = baseDen := by
  decide +kernel

def freeDen : Box :=
  ⟨⟨479619480248, 479619480259, true⟩,
   .zero,
   ⟨-3110646070650, -3110646070588, true⟩,
   .zero⟩

theorem freeDenExact : leadB-tailB*zBox = freeDen := by
  decide +kernel

def singleB : Box :=
  ⟨⟨51360492382, 51360492392, true⟩,
   .zero,
   ⟨913886901840, 913886901985, true⟩,
   .zero⟩

theorem singleBExact :
    tBox*(leadB*(uB*zsB+csB)+tBox*uB*(xW*qB+zeB))/baseDen = singleB := by
  decide +kernel

theorem guards : 0 < puB.v.lo ∧ 0 < pzB.v.lo ∧ 0 < baseDen.v.lo ∧ 0 < freeDen.v.lo := by
  decide +kernel

/-- Base and free values use distinct denominator jets. -/
theorem solve (h : x ∈ wide) :
    Cert x pzB (fun y ↦ Short.P (T y) (Y y)) ∧
    Cert x freeDen (fun y ↦ Short.D (T y) (Y y)) ∧
    Cert x singleB (fun y ↦ Short.single (T y)) := by
  obtain ⟨_,t,z⟩ := coords h
  have u₀ := (redInputs h).2.1
  obtain ⟨ze,ce,zs,cs⟩ := rows h
  obtain ⟨dp,_,dd,_⟩ := guards
  have pu := unitC.sub ((t.mul xC).mul u₀)
  rw [puBExact] at pu
  have q : Cert x qB (fun y ↦ Short.q (T y)) := by
    rw [← qBExact]
    exact (unitC.add (t.mul ((u₀.mul ze).add ce))).div pu dp
  have a := unitC.sub (t.mul q)
  have b := t.mul (xC.add (t.mul ze))
  have d : Cert x baseDen (fun y ↦ Short.D (T y) (u (T y))) := by
    rw [← baseDenExact]
    exact a.sub (b.mul u₀)
  rw [← pzBExact, ← freeDenExact, ← singleBExact]
  exact ⟨unitC.sub ((t.mul xC).mul z), a.sub (b.mul z),
    (t.mul ((a.mul ((u₀.mul zs).add cs)).add
      ((t.mul u₀).mul ((xC.mul q).add ze)))).div d dd⟩

end Domino.Motif.Eight.WideTime
