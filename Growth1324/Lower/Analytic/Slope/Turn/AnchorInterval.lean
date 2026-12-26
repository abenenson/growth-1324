module

public import Growth1324.Lower.Analytic.Slope.Test.TotalInterval

/-! # One box around the anchor total

`betaV` is the toll-weighted sum of the promoted anchors. Here it is enclosed without a cell for any
promoted anchor and without slices: it lies between 0 and `tollMass * cutRead actual.point 0`.

* Section 1: one certified cell of `cutRead` at the actual point, from the certified rows of the block.
* Section 2: `tollMass` from the absolute values of the toll cells, page by page.
* Section 3: the box, and the same upper end for every promoted anchor at a depth.

The box is wide. It is useful only where its factor is a narrow cell around zero, as in `lineTotal`. -/
@[expose] public section

/-! ## 1. The read at anchor zero -/

namespace Domino.Motif.Eight.BlockDiv
open Station Spatial WideTime
set_option maxRecDepth 2048

/-- Without feedback the solve at value zero has one denominator, `1 - Q.empty`. -/
theorem solve_plain (m : Block) (h : m.R = zeroSix) (B : Six) :
    m.solve B 0 = ⟨m.empty B,m.single B,B.val,B.l/(1-m.Q.empty),
      (B.tree+m.t*chosen.y*(B.l/(1-m.Q.empty))*m.Q.empty)/(1-m.Q.empty),
      (B.ll+m.t*(B.l/(1-m.Q.empty))*m.Q.empty+B.l/(1-m.Q.empty)*m.Q.single)/(1-m.Q.empty)⟩ := by
  simp [Block.solve,Block.valPart,Block.lastPart,Block.treePart,Block.twoPart,Block.den,
    Block.valDen,Block.coeff,h,zeroSix]

def plainDen : Grid := Compact.Cell.one-Qscaled.empty
def cutL : Grid := Wrow.l/plainDen
def cutTree : Grid := (Wrow.tree+tBox.v*yB.v*cutL*Qscaled.empty)/plainDen
def cutTwo : Grid := (Wrow.ll+tBox.v*cutL*Qscaled.empty+cutL*Qscaled.single)/plainDen
def cutTop : Grid := Wrow.val+lastCell*cutL+dtCell*cutTree+pairCell*cutTwo
def cutCell : Grid := cutTop/cutResult

theorem plainPos : 0 < plainDen.lo := by
  decide +kernel
theorem cutPos : 0 < cutResult.lo := by
  decide +kernel

/-- The read at anchor zero as written integers, in units of 1e-12. -/
def cutReadCell : Grid := ⟨17003479600574,17003479604981,true⟩

theorem cutReadExact : cutCell = cutReadCell := by
  decide +kernel

/-- The width is below 4.5e-9, and the read lies between 17 and 17.01. -/
theorem cutReadWidth : cutReadCell.hi-cutReadCell.lo = 4407 ∧
    17*10^12 < cutReadCell.lo ∧ cutReadCell.hi < 17010*10^9 := by
  decide +kernel

variable {x : Point}

/-- The three red coefficients at any point of the box, as in `divisorBound`. -/
theorem redCells (h : x ∈ wide) : Bound lastCell (chosen.dl x.1 x.2.1) ∧
    Bound dtCell (chosen.dt x.1 x.2.1) ∧ Bound pairCell (chosen.dll x.1 x.2.1) := by
  have s := (coords h).1.val
  have t := (coords h).2.1.val
  have X := (xC (x := x)).val
  have dt : Bound dtCell (chosen.dt x.1 x.2.1) :=
    t.mul (((iC (x := x)).val.mul (oneBound.add s)).add
      (((s.mul (hC (x := x)).val).mul (cC (x := x)).val).div X xPos))
  have dp : Bound pairCell (chosen.dll x.1 x.2.1) :=
    t.mul (((oC (x := x)).val.mul (oneBound.add s)).add
      (((s.mul (bC (x := x)).val).mul (dC (x := x)).val).div X xPos))
  exact ⟨(t.mul ((aC (x := x)).val.add (s.mul (mC (x := x)).val))).add
    (t.mul (((yC (x := x)).val.mul dt).add dp)),dt,dp⟩

theorem cutTopBound (h : x ∈ wide) : Bound cutTop
    (chosen.J x.1 x.2.1 ((frozenBlock (some 0) x).solve (fullW x) 0)) := by
  have t : Bound tBox.v x.2.1 := (coords h).2.1.val
  have y : Bound yB.v chosen.y := (yC (x := x)).val
  have W := complete h
  have Q : Covers Qscaled ((fullQ x).scale x.2.1) := (full h).scale t
  obtain ⟨dl,dt,dp⟩ := redCells h
  have d : Bound plainDen (1-((fullQ x).scale x.2.1).empty) := oneBound.sub Q.empty
  have l : Bound cutL ((fullW x).l/(1-((fullQ x).scale x.2.1).empty)) := W.l.div d plainPos
  have r := (W.tree.add (((t.mul y).mul l).mul Q.empty)).div d plainPos
  have p := ((W.ll.add ((t.mul l).mul Q.empty)).add (l.mul Q.single)).div d plainPos
  rw [solve_plain (frozenBlock (some 0) x) rfl]
  exact ((W.val.add (dl.mul l)).add (dt.mul r)).add (dp.mul p)

theorem cutBound (h : x ∈ wide) : Bound cutCell (cutRead x 0) := by
  have e : (frozenBlock (some 0) x).rhs x.1 (fullW x) 0 =
      chosen.J x.1 x.2.1 ((frozenBlock (some 0) x).solve (fullW x) 0) :=
    sub_eq_self.mpr (mul_zero _)
  change Bound cutCell ((frozenBlock (some 0) x).rhs x.1 (fullW x) 0/
    (frozenBlock (some 0) x).divisor x.1)
  rw [e]
  exact (cutTopBound h).div (enclosures h 0).1 cutPos

end Domino.Motif.Eight.BlockDiv

/-! ## 2. Absolute tolls -/

namespace Domino.Motif.Eight.Spatial
noncomputable section

variable {q : ℕ} {c : Compact.Cell q} {r : ℝ}

/-- The cell of `|r|` from the cell of `r`. -/
def absCell (c : Compact.Cell q) : Compact.Cell q :=
  ⟨max 0 (max c.lo (-c.hi)),max (-c.lo) c.hi,c.ok⟩

theorem Bound.magnitude (h : Bound c r) : Bound (absCell c) |r| := by
  have e : |r| * ((Compact.scale q : ℤ):ℝ) = |r*((Compact.scale q : ℤ):ℝ)| := by
    rw [abs_mul,abs_of_pos (Compact.Cell.pos q)]
  obtain ⟨a,b⟩ := h.mem
  refine ⟨h.ok,?_⟩
  change ((max 0 (max c.lo (-c.hi)) : ℤ):ℝ) ≤ |r| * ((Compact.scale q : ℤ):ℝ) ∧
    |r| * ((Compact.scale q : ℤ):ℝ) ≤ ((max (-c.lo) c.hi : ℤ):ℝ)
  rw [e]
  simp only [Int.cast_max,Int.cast_neg,Int.cast_zero]
  exact ⟨max_le (abs_nonneg _) (max_le (a.trans (le_abs_self _)) ((neg_le_neg b).trans (neg_le_abs _))),
    abs_le'.mpr ⟨b.trans (le_max_right _ _),(neg_le_neg a).trans (le_max_left _ _)⟩⟩

end
end Domino.Motif.Eight.Spatial

namespace Domino.Motif.Eight.Trajectory
open Forest Station Spatial Set
noncomputable section

variable {m : Menu} (f : Frozen m) {t : Ticks} {ι : Type} {I : Finset ι}
  {P : ι → Finset (ℕ × Forest)}

theorem tollMass_rows : tollMass f = ∑ j ∈ seenRows m, |(f.rates j.1).toll j.2| := by
  rw [tollMass,seenRows,Finset.sum_product]
  rfl

/-- Row by row, the absolute value of the toll cell that the slope test already uses. -/
def massCell (t : Ticks) (I : Finset ι) (P : ι → Finset (ℕ × Forest)) : Compact.Cell (12+8) :=
  pageCell I P fun j ↦ absCell (fromTicks t j.1 j.2).toll

theorem massBound (hf : Binds f t) (g : readyTicks m t = true) (c : Pages (seenRows m) I P) :
    Bound (massCell t I P) (tollMass f) := by
  simp only [readyTicks,decide_eq_true_eq] at g
  rw [tollMass_rows]
  refine pageBound c fun k hk j hj ↦ ?_
  have i : j ∈ seenRows m := by
    rw [c.cover]
    exact Finset.mem_biUnion.mpr ⟨k,hk,hj⟩
  exact (tickToll f hf i
    (g j.1 (Finset.mem_product.mp i).1 j.2 (Finset.mem_product.mp i).2)).magnitude

/-- Each page can be evaluated on its own. Only the page cells enter the total. -/
theorem massPages {L : ι → Compact.Cell (12+8)}
    (h : ∀ k ∈ I, collect (P k) (fun j ↦ absCell (fromTicks t j.1 j.2).toll) = L k) :
    massCell t I P = collect I L := by
  have o : (∀ k ∈ I, (collect (P k) fun j ↦ absCell (fromTicks t j.1 j.2).toll).ok = true) ↔
      ∀ k ∈ I, (L k).ok = true :=
    forall₂_congr fun k hk ↦ by rw [h k hk]
  have lo := Finset.sum_congr rfl fun k hk ↦ congrArg Compact.Cell.lo (h k hk)
  have hi := Finset.sum_congr rfl fun k hk ↦ congrArg Compact.Cell.hi (h k hk)
  exact congr (congr (congrArg (Compact.Cell.mk (p := 12+8)) lo) hi) (decide_eq_decide.mpr o)

/-! ## 3. The box -/

/-- The exact interval. No promoted anchor and no slice occurs in its upper end. -/
theorem betaV_box : betaV f actual.point.2.1 ∈ Icc 0 (tollMass f*cutRead actual.point 0) := by
  have z : stateSum f 0 actual.point.2.1 = betaV f actual.point.2.1 :=
    actual.cert.turn.stateSum_zero f actual.cert.off
  refine ⟨actual.cert.turn.betaV_nonneg f actual.cert.off,?_⟩
  rw [← z]
  exact (le_abs_self _).trans (actual_weighted_bound f ⟨le_rfl,actual.cert.turn.pos.le⟩)

theorem cutReadBound : Bound BlockDiv.cutReadCell (cutRead actual.point 0) := by
  rw [← BlockDiv.cutReadExact]
  exact BlockDiv.cutBound actual.cert.widePoint

/-- From 0 to the upper end of the product, from any cell around `tollMass`. -/
def totalBox (M : Compact.Cell (12+8)) : Compact.Cell (12+8) :=
  spanCell .zero (M*fineCell 8 BlockDiv.cutReadCell)
/-- Any enclosure of the absolute toll sum gives an enclosure of the anchor total via `totalBox`. -/
theorem totalBoxBound {M : Compact.Cell (12+8)} (h : Bound M (tollMass f)) :
    Bound (totalBox M) (betaV f actual.point.2.1) :=
  zeroBound.span (h.mul (cutReadBound.toFine 8)) (betaV_box f)

/-- The single anchor cell of `lineTotal`, from the rates and a division of the menu into pages. -/
theorem betaV_cell (hf : Binds f t) (g : readyTicks m t = true) (c : Pages (seenRows m) I P) :
    Bound (totalBox (massCell t I P)) (betaV f actual.point.2.1) :=
  totalBoxBound f (massBound f hf g c)

/-- One interval for every promoted anchor at a depth, for every label. -/
theorem promoted_range (d : ℕ) (u : Forest) :
    anchored (some d) true u actual.point.2.1 ∈ Icc 0 (cutRead actual.point 0) := by
  have r : (stateA (some d) true u 0 actual.point.2.1).val ∈
      Icc 0 (cutMass actual.marker actual.point.2.1) :=
    actual.cert.turn.state_range actual.cert.off ⟨le_rfl,actual.cert.turn.pos.le⟩ d u
  have e : (stateA (some d) true u 0 actual.point.2.1).val =
      anchored (some d) true u actual.point.2.1 :=
    actual.cert.turn.anchor_end actual.cert.off (some d) true u
  rw [← e]
  exact ⟨r.1,r.2.trans actual_cut_envelope⟩

def anchorBox : Compact.Cell (12+8) := spanCell .zero (fineCell 8 BlockDiv.cutReadCell)

theorem anchorBound (d : ℕ) (u : Forest) :
    Bound anchorBox (anchored (some d) true u actual.point.2.1) :=
  zeroBound.span (cutReadBound.toFine 8) (promoted_range d u)

end
end Domino.Motif.Eight.Trajectory
