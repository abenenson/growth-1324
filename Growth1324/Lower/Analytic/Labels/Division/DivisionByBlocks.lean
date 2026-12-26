module

public import Growth1324.Lower.Analytic.Labels.Slices.ReducedLabels
public import Growth1324.Lower.Analytic.Labels.Division.DivisionAgrees

/-! # Typed clients of the signed quotient at the slices

Three real divisors occur at a slice and must not be exchanged: the red one `redDiv`, the
undepthed one `siteDiv none` and the depthed one `siteDiv (some d)`. A `DivCell` carries in its type
the divisor and the marker that it encloses.

At `19/100` the undepthed divisor is negative, which `Growth1324.Lower.Analytic.Labels.Slices.ReducedLabels`
proves without any cell. At `7/20` this file reads the sign from a supplied cell. `Labels/Values/StoredValues.lean` proves it negative, and a cell
that contains zero gives nothing. No cell and no sign is supplied by this file. -/
@[expose] public section

/-! ## 1. The promoted value is one quotient by the site divisor -/

namespace Domino.Motif.Eight.SliceReal
open Forest Weights Set
noncomputable section

variable {T Y : ℝ → ℝ} {w D s : ℝ}

/-- `endRhs` over `siteDiv`, at an interior marker. Only nonvanishing is used. -/
theorem valueAt (h : Turn T Y w D) (o : OffSite w (T w) (Y w)) (hs : s ∈ Ioo 0 w)
    (k : Option ℕ) (a c : Forest) (p : (siteBlock k (T w) s).Pivots)
    (nd : siteDiv k (T w) s ≠ 0) :
    (stateA k true (node c a) s (T w)).val = endRhs k a c (T w) s/siteDiv k (T w) s := by
  have e := (siteBlock k (T w) s).residual p (h.end_red o hs k true (node c a))
    (h.end_transfer o hs k a c)
  rw [eq_div_iff nd,mul_comm]
  exact e.symm

end
end Domino.Motif.Eight.SliceReal

/-! ## 2. Three divisors, kept apart by type -/

namespace Domino.Motif.Eight.Arith.Signed
open Forest Weights Spatial Promoted
open Trajectory (actual)
noncomputable section

/-- Each site divisor is the red divisor minus its block response to `zeroSix` and value `1`. -/
theorem site_red (k : Option ℕ) (t s : ℝ) : siteDiv k t s =
    redDiv t s-chosen.J s t ((siteBlock k t s).solve zeroSix 1) := rfl

/-- The depth itself never enters. Only `none` against `some` matters. -/
theorem site_depth (d e : ℕ) (t s : ℝ) : siteDiv (some d) t s = siteDiv (some e) t s := rfl

/-- The exact gap between the depthed and the undepthed divisor. -/
theorem site_gap (d : ℕ) (t s : ℝ) : siteDiv (some d) t s-siteDiv none t s =
    chosen.J s t ((siteBlock none t s).solve zeroSix 1)-
      chosen.J s t ((siteBlock (some d) t s).solve zeroSix 1) := by
  rw [site_red (some d),site_red none]
  ring

inductive Kind where
  | red
  | site (k : Option ℕ)

def Kind.real (i : Kind) (s : ℝ) : ℝ :=
  match i with
  | .red => redDiv actual.point.2.1 s
  | .site k => siteDiv k actual.point.2.1 s

/-- A cell with the one divisor and the one marker that it encloses. -/
structure DivCell (q : ℕ) (s : ℝ) (i : Kind) where
  cell : Compact.Cell q
  sound : Bound cell (i.real s)

variable {q : ℕ} {s : ℝ} {i : Kind}

/-- Divide by a typed divisor. The flag of the result is the only test. -/
theorem DivCell.divide (D : DivCell q s i) {n : Compact.Cell q} {r : ℝ} (h : Bound n r)
    (v : (n.divideSigned D.cell).ok = true) :
    Bound (n.divideSigned D.cell) (r/i.real s) ∧ i.real s ≠ 0 :=
  divideChecked h.mem D.sound.mem v

theorem DivCell.sign (D : DivCell q s i) (v : D.cell.signFlag = true) :
    (0 < D.cell.lo ∧ 0 < i.real s) ∨ (D.cell.hi < 0 ∧ i.real s < 0) :=
  D.sound.mem.sign (Compact.Cell.signFlag_iff.mp v).2

/-! ## 3. The computed divisor cells

The determinant is enclosed from the three pivot guards alone. Its own guard is tested later. -/

/-- The computed determinant cell of the block `k`. -/
abbrev detCellOf (z : Site (SCell q)) (k : Option ℕ) : Compact.Cell q :=
  ((blockOf z k).divisor z.K z.red).cell

/-- Three pivots. The determinant guard is absent on purpose. -/
structure Pivot (z : Site (SCell q)) (k : Option ℕ) : Prop where
  outer : SCell.Safe ((blockOf z k).den z.K (blockOf z k).R.empty)
  value : SCell.Safe ((blockOf z k).valDen z.K)
  inner : SCell.Safe ((blockOf z k).den z.K (blockOf z k).R.val)

theorem Pivot.of_safe {z : Site (SCell q)} {k : Option ℕ}
    (g : (blockOf z k).Safe z.K SCell.Safe z.red) : Pivot z k := ⟨g.outer,g.value,g.inner⟩

theorem rhsVec (m : Eight.Block) (s b : ℝ) (B : Six) :
    (blockVec m).rhs coefR (redR s m.t) (vec B) b = m.rhs s B b := rfl

variable {A : Six} {N : Finset Forest} {z : Site (SCell q)}

theorem det_sound (h : SiteRel (rel := Holds) N z (blueSite s A)) (k : Option ℕ)
    (g : Pivot z k) : Bound (detCellOf z k) (siteDiv k actual.point.2.1 s) := by
  have b := (cellSound q).blockRel h k
  rw [blockAt] at b
  have d := divisorRel (cellSound q) h.K b h.red g.outer g.value g.inner
  have e : (blockVec (siteBlock k actual.point.2.1 s)).divisor (blueSite s A).K
      (blueSite s A).red = siteDiv k actual.point.2.1 s := divisorVec _ s
  exact Eq.subst (motive := Holds ((blockOf z k).divisor z.K z.red)) e d

theorem rhs_sound (h : SiteRel (rel := Holds) N z (blueSite s A)) (k : Option ℕ)
    (g : Pivot z k) {B : Vec (SCell q)} {R : Six} {b : SCell q} {r : ℝ}
    (hB : VecRel Holds B (vec R)) (hb : Holds b r) :
    Bound ((blockOf z k).rhs z.K z.red B b).cell
      ((siteBlock k actual.point.2.1 s).rhs s R r) := by
  have H := cellSound q
  have m := H.blockRel h k
  rw [blockAt] at m
  have d : Holds ((blockOf z k).rhs z.K z.red B b)
      ((blockVec (siteBlock k actual.point.2.1 s)).rhs (blueSite s A).K (blueSite s A).red
        (vec R) r) :=
    H.sub (H.jRel h.red (solveRel H h.K m g.outer g.value g.inner hB H.zero))
      (H.mul h.red.cs hb)
  have e : (blockVec (siteBlock k actual.point.2.1 s)).rhs (blueSite s A).K (blueSite s A).red
      (vec R) r = (siteBlock k actual.point.2.1 s).rhs s R r := rhsVec _ s r R
  exact Eq.subst (motive := Holds ((blockOf z k).rhs z.K z.red B b)) e d

theorem pivots_real (h : SiteRel (rel := Holds) N z (blueSite s A)) (k : Option ℕ)
    (g : Pivot z k) : (siteBlock k actual.point.2.1 s).Pivots := by
  have b := (cellSound q).blockRel h k
  rw [blockAt] at b
  have o := guard_ne g.outer (denRel (cellSound q) h.K b b.R.empty)
  have v := guard_ne g.value (valRel (cellSound q) h.K b)
  have i := guard_ne g.inner (denRel (cellSound q) h.K b b.R.val)
  exact ⟨o,v,i⟩

/-- The red cell of a table, with its type. -/
def redCell (h : SiteRel (rel := Holds) N z (blueSite s A)) : DivCell q s .red :=
  ⟨z.red.div.cell,h.red.div⟩

/-- The site cell of a table, with its type. Use `none` for the undepthed divisor. -/
def siteCell (h : SiteRel (rel := Holds) N z (blueSite s A)) (k : Option ℕ) (g : Pivot z k) :
    DivCell q s (.site k) := ⟨detCellOf z k,det_sound h k g⟩

/-! ## 4. The undepthed quotient that `promU` evaluates -/

/-- Numerator and determinant of the undepthed block, divided by the checked operation. -/
def valueCell (z : Site (SCell q)) (B : Vec (SCell q)) (b : SCell q) : Compact.Cell q :=
  ((blockOf z none).rhs z.K z.red B b).cell.divideSigned (detCellOf z none)

/-- `Block.away` uses this quotient and no other division by the determinant. -/
theorem away_value (z : Site (SCell q)) (B : Vec (SCell q)) (b : SCell q) :
    (blockOf z none).away z.K z.red b B =
      (blockOf z none).solve z.K B ⟨valueCell z B b⟩ :=
  congrArg (fun v : Compact.Cell q ↦ (blockOf z none).solve z.K B ⟨v⟩)
    (div_cell ((blockOf z none).rhs z.K z.red B b) ((blockOf z none).divisor z.K z.red))

/-- One flag certifies the promoted value. The strict sign of the determinant cell is not a
premise: it is contained in the flag. -/
theorem value_sound (h : SiteRel (rel := Holds) N z (blueSite s A)) (g : Pivot z none)
    (hs : s ∈ Set.Ioo 0 actual.marker) {a c : Forest} {B : Vec (SCell q)} {b : SCell q}
    (hB : VecRel Holds B (vec (sourceVector none a c s actual.point.2.1)))
    (hb : Holds b (anchored none true (.node c a) actual.point.2.1))
    (v : (valueCell z B b).ok = true) :
    Bound (valueCell z B b) (stateA none true (.node c a) s actual.point.2.1).val := by
  obtain ⟨u,nd⟩ := (siteCell h none g).divide (rhs_sound h none g hB hb) v
  have e : (stateA none true (.node c a) s actual.point.2.1).val =
      endRhs none a c actual.point.2.1 s/siteDiv none actual.point.2.1 s :=
    SliceReal.valueAt actual.cert.turn actual.cert.off hs none a c (pivots_real h none g) nd
  rw [e]
  exact u

/-- The value cell of one label. `n` is the fuel left for the smaller promoted labels, exactly as
in `promU z (n+1) (.node c a)`. -/
def labelCell (z : Site (SCell q)) (n : ℕ) (a c : Forest) : Compact.Cell q :=
  valueCell z (source z none a c (promU z n)) (z.anchor none true (.node c a))

/-- Every input of the quotient comes from the site table. Nothing is supplied by hand. -/
theorem label_sound (h : SiteRel (rel := Holds) N z (blueSite s A))
    (hs : s ∈ Set.Ioo 0 actual.marker) (red : z.red.div.Safe)
    (g : (blockOf z none).Safe z.K SCell.Safe z.red)
    (base : BaseLaw s A (six blueCount chosen.blue s actual.point.2.1))
    {n : ℕ} {a c : Forest} (hu : .node c a ∈ N)
    (le : Checker.Direct.Cuts.nodes (.node c a) ≤ n+1) :
    Bound (labelCell z n a c) (stateA none true (.node c a) s actual.point.2.1).val := by
  have nz : redDiv actual.point.2.1 s ≠ 0 := guard_ne red h.red.div
  obtain ⟨piv,nd⟩ := blockGuard h g
  have st (v : Forest) : states (blueSite s A) v none = statesAt s v none :=
    exact_states hs nz base v none trivial
  have e : source (blueSite s A) none a c (promU (blueSite s A) n) =
      vec (sourceVector none a c s actual.point.2.1) := by
    refine sourceAt st a c fun x hx ↦ promotedSlice hs nz piv nd base n x.1 ?_
    have m : (x.1,x.2) ∈ otherCuts none (.node c a) := by
      rw [(cutsList none (.node c a)).1]
      exact List.mem_toFinset.mpr hx
    have l := other_smaller m
    omega
  have B := (cellSound q).sourceRel h red (k := none) trivial hu (p := promU z n)
    (P := promU (blueSite s A) n) fun u hu ↦ (cellSound q).promRel h red g n u hu
  rw [e] at B
  have b : Holds (z.anchor none true (.node c a))
      (anchored none true (.node c a) actual.point.2.1) := h.anchor none trivial true _ hu
  have r := rhs_sound h none (.of_safe g) B b
  have d := det_sound h none (.of_safe g)
  exact value_sound h (.of_safe g) hs B b (Compact.Cell.divideSigned_ok.mpr ⟨r.ok,d.ok,g.det⟩)

/-! ## 5. One Boolean for the five guards of a slice -/

/-- The red divisor, the three undepthed pivots and the undepthed determinant. -/
def slicePass (z : Site (SCell q)) : Bool :=
  z.red.div.cell.signFlag &&
    ((blockOf z none).den z.K (blockOf z none).R.empty).cell.signFlag &&
    ((blockOf z none).valDen z.K).cell.signFlag &&
    ((blockOf z none).den z.K (blockOf z none).R.val).cell.signFlag &&
    (detCellOf z none).signFlag

theorem slice_guards (v : slicePass z = true) :
    z.red.div.Safe ∧ (blockOf z none).Safe z.K SCell.Safe z.red := by
  simp only [slicePass,Bool.and_eq_true] at v
  obtain ⟨⟨⟨⟨r,o⟩,w⟩,i⟩,d⟩ := v
  exact ⟨(Compact.Cell.signFlag_iff.mp r).2,(Compact.Cell.signFlag_iff.mp o).2,
    (Compact.Cell.signFlag_iff.mp w).2,(Compact.Cell.signFlag_iff.mp i).2,
    (Compact.Cell.signFlag_iff.mp d).2⟩

/-- A determinant cell that touches or straddles zero closes the whole slice. -/
theorem slice_refused (l : (detCellOf z none).lo ≤ 0) (u : 0 ≤ (detCellOf z none).hi) :
    slicePass z = false := by
  refine Bool.eq_false_iff.mpr fun v ↦ ?_
  have g : 0 < (detCellOf z none).lo ∨ (detCellOf z none).hi < 0 := (slice_guards v).2.det
  rcases g with g|g
  · exact absurd g (not_lt.mpr l)
  exact absurd g (not_lt.mpr u)

/-! ## 6. Which branch each slice takes -/

/-- The red divisor is negative at `19/100` and positive at `7/20`. Both are theorems of the
library about the actual turn. Neither says anything about `siteDiv none`. -/
theorem red_flip : redDiv actual.point.2.1 (19/100) < 0 ∧ 0 < redDiv actual.point.2.1 (7/20) :=
  ⟨left_test (Trajectory.left_floor.trans actual.cert.widePoint.1.2.1),
    red_pos_of_right actual.cert.turn.size_pos.le actual.cert.turn.upper (by norm_num)
      (by norm_num) (actual.cert.sharp_pin.2.trans (by norm_num))⟩

/-- LOW. A red cell that passes its guard is negative. -/
theorem low_red (h : SiteRel (rel := Holds) N z (blueSite (19/100) A))
    (v : z.red.div.cell.signFlag = true) : z.red.div.cell.hi < 0 := by
  rcases (redCell h).sign v with ⟨_,d⟩|⟨u,_⟩
  · exact absurd d (not_lt.mpr red_flip.1.le)
  exact u

/-- NEAR. A red cell that passes its guard is positive. This is not the undepthed sign. -/
theorem near_red (h : SiteRel (rel := Holds) N z (blueSite (7/20) A))
    (v : z.red.div.cell.signFlag = true) : 0 < z.red.div.cell.lo := by
  rcases (redCell h).sign v with ⟨l,_⟩|⟨_,d⟩
  · exact l
  exact absurd d (not_lt.mpr red_flip.2.le)

/-- At `19/100`, given the site relation and pivots, a passing determinant cell is negative and division negates both cells. -/
theorem low_negative (h : SiteRel (rel := Holds) N z (blueSite (19/100) A)) (g : Pivot z none)
    (v : (detCellOf z none).signFlag = true) :
    (detCellOf z none).hi < 0 ∧ ∀ n : Compact.Cell q,
      n.divideSigned (detCellOf z none) = (-n)/(-(detCellOf z none)) := by
  have b := det_sound h none g
  have t : 0 < actual.point.2.1 := actual.cert.turn.size_pos
  have l : siteDiv none actual.point.2.1 (19/100) ≤ -actual.point.2.1 := Bind.left_undepthed
  rcases b.mem.sign (Compact.Cell.signFlag_iff.mp v).2 with ⟨_,d⟩|⟨u,_⟩
  · exact absurd d (not_lt.mpr (l.trans (neg_nonpos.mpr t.le)))
  exact ⟨u,fun n ↦ Compact.Cell.divideSigned_neg (not_lt.mpr (b.mem.ordered.trans u.le))⟩

/-- At `7/20` a passing cell gives this disjunction. `Labels/Values/StoredValues.lean` rules out the positive case in `near_table`. -/
theorem near_sign (h : SiteRel (rel := Holds) N z (blueSite (7/20) A)) (g : Pivot z none)
    (v : (detCellOf z none).signFlag = true) :
    (0 < (detCellOf z none).lo ∧ 0 < siteDiv none actual.point.2.1 (7/20)) ∨
      ((detCellOf z none).hi < 0 ∧ siteDiv none actual.point.2.1 (7/20) < 0) :=
  (det_sound h none g).mem.sign (Compact.Cell.signFlag_iff.mp v).2

/-- What would settle the sign at `7/20` without a cell. The library bounds the DEPTHED
divisor below by `107/10000`. `near_gap` in `Labels/Values/StoredValues.lean` refutes `gap` at this turn. -/
theorem near_positive_of_gap
    (gap : chosen.J (7/20) actual.point.2.1
        ((siteBlock none actual.point.2.1 (7/20)).solve zeroSix 1)-
      chosen.J (7/20) actual.point.2.1
        ((siteBlock (some 0) actual.point.2.1 (7/20)).solve zeroSix 1) < 107/10000) :
    0 < siteDiv none actual.point.2.1 (7/20) := by
  have f : 107/10000 ≤ siteDiv (some 0) actual.point.2.1 (7/20) :=
    actual.cert.near_floor actual.cert.near_mem
  have e := site_gap 0 actual.point.2.1 (7/20)
  linarith

end
end Domino.Motif.Eight.Arith.Signed

/-! ## 7. The slices of the binder -/

namespace Domino.Motif.Bind
open Finset Forest Eight Eight.Arith Eight.Trajectory Eight.Spatial
noncomputable section

variable {m : Menu} {s : ℝ} {z : Arith.Site (SCell 20)} {n : ℕ} {a c : Forest}

/-- `SliceInputs` with its five sign guards replaced by the one Boolean `slicePass`. The other
fields remain except for `inside`, which `toSlice` takes separately. -/
structure SignedInputs (m : Menu) (s : ℝ) (z : Arith.Site (SCell 20)) where
  A : Six
  N : Finset Forest
  menu : m.labels ⊆ N
  cells : SiteRel (rel := Holds) N z (Arith.Promoted.blueSite s A)
  base : BaseLaw s A (Eight.six blueCount chosen.blue s actual.point.2.1)
  pass : Arith.Signed.slicePass z = true

def SignedInputs.toSlice (h : SignedInputs m s z) (i : s ∈ Set.Ioo 0 actual.marker) :
    SliceInputs m s z where
  A := h.A
  inside := i
  red := (Arith.Signed.slice_guards h.pass).1
  common := (Arith.Signed.slice_guards h.pass).2
  N := h.N
  menu := h.menu
  cells := h.cells
  base := h.base

/-- The value slot of every promoted undepthed label of the finite set, at an interior slice. -/
theorem SignedInputs.value (h : SignedInputs m s z) (i : s ∈ Set.Ioo 0 actual.marker)
    (hu : .node c a ∈ h.N) (le : Checker.Direct.Cuts.nodes (.node c a) ≤ n+1) :
    Bound (Arith.Signed.labelCell z n a c)
      (stateA none true (.node c a) s actual.point.2.1).val :=
  Arith.Signed.label_sound h.cells i (Arith.Signed.slice_guards h.pass).1
    (Arith.Signed.slice_guards h.pass).2 h.base hu le

/-- Client at `19/100`: the enclosure and the forced negative branch. -/
theorem SignedInputs.low (h : SignedInputs m (19/100) z) (hu : .node c a ∈ h.N)
    (le : Checker.Direct.Cuts.nodes (.node c a) ≤ n+1) :
    Bound (Arith.Signed.labelCell z n a c)
        (stateA none true (.node c a) (19/100) actual.point.2.1).val ∧
      (Arith.Signed.detCellOf z none).hi < 0 := by
  have g := (Arith.Signed.slice_guards h.pass).2
  have d := Arith.Signed.det_sound h.cells none (.of_safe g)
  exact ⟨h.value slices_inside.1 hu le,(Arith.Signed.low_negative h.cells (.of_safe g)
    (Compact.Cell.signFlag_iff.mpr ⟨d.ok,g.det⟩)).1⟩

/-- Client at `7/20`: the enclosure, and the sign as a conclusion of the supplied cell. -/
theorem SignedInputs.near (h : SignedInputs m (7/20) z) (hu : .node c a ∈ h.N)
    (le : Checker.Direct.Cuts.nodes (.node c a) ≤ n+1) :
    Bound (Arith.Signed.labelCell z n a c)
        (stateA none true (.node c a) (7/20) actual.point.2.1).val ∧
      ((0 < (Arith.Signed.detCellOf z none).lo ∧ 0 < siteDiv none actual.point.2.1 (7/20)) ∨
        ((Arith.Signed.detCellOf z none).hi < 0 ∧
          siteDiv none actual.point.2.1 (7/20) < 0)) := by
  have g := (Arith.Signed.slice_guards h.pass).2
  have d := Arith.Signed.det_sound h.cells none (.of_safe g)
  exact ⟨h.value slices_inside.2.1 hu le,Arith.Signed.near_sign h.cells (.of_safe g)
    (Compact.Cell.signFlag_iff.mpr ⟨d.ok,g.det⟩)⟩

/-- Three slices, three Booleans, and the existing premise of `twelve`. -/
def signedTwelve {low near far : Arith.Site (SCell 20)} (x : SignedInputs m (19/100) low)
    (y : SignedInputs m (7/20) near) (w : SignedInputs m (487/1000) far) :
    TwelveFacts m (tableOf low) (tableOf near) (tableOf far) :=
  twelveInputs (x.toSlice slices_inside.1) (y.toSlice slices_inside.2.1)
    (w.toSlice slices_inside.2.2)

end
end Domino.Motif.Bind
