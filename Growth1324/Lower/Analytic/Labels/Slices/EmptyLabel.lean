module

public import Growth1324.Lower.Analytic.Labels.Division.DivisionByBlocks

/-! # The empty-label rows of a slice

`BaseLaw` is the open premise of
`Growth1324.Lower.Markers.Cells.MarkerTables`: at a marker below the turn, the row of the empty label
and its five depth rows follow the finite recursion. It speaks about exact real states only, so no cell
and no table can enter its proof. Here it is proved at every interior marker with a nonzero red divisor.
The vector `A` is fixed to the actual full vector. `base_forces` shows that this choice is not free. -/
@[expose] public section

/-! ## 1. Endpoint limits of the empty-label equations -/

namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section

variable {T Y : ℝ → ℝ} {w D s : ℝ}

theorem gate_bound (d : ℕ) (a : Forest) : |gate d a| ≤ cutCount a := by
  unfold gate
  split
  · rw [abs_one]
    exact cutCount_one a
  rw [abs_zero]
  exact zero_le_one.trans (cutCount_one a)

theorem Turn.left_one (h : Turn T Y w D) (o : OffSite w (T w) (Y w)) (hs : s ∈ Icc 0 w) :
    LeftSix w (fun x ↦ six allCount (fun _ ↦ 1) s (T x)) := by
  refine h.fixed_six o le_rfl (G := fun _ ↦ 1) ?_ s hs
  intro a
  rw [abs_one]
  exact cutCount_one a

theorem Turn.left_gate (h : Turn T Y w D) (o : OffSite w (T w) (Y w)) (hs : s ∈ Icc 0 w)
    (d : ℕ) : LeftSix w (fun x ↦ six blueCount (priced (gate d)) s (T x)) := by
  refine h.fixed_six o blue_sub (G := priced (gate d)) ?_ s hs
  intro a
  rw [priced,blue,abs_mul,abs_of_pos (positive _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (price_range _).2).trans (gate_bound d a)

/-- Companion of `Turn.marker_Q`, for the vector with all blue counts and no price. -/
theorem Turn.marker_A (h : Turn T Y w D) (o : OffSite w (T w) (Y w)) (hs : s ∈ Ioo 0 w)
    (safe : safeAt s (T w) (markerValue (T w) s)) :
    six allCount (fun _ ↦ 1) s (T w) = fullA (s,T w,markerValue (T w) s) := by
  have sm := hs.2.le.trans h.small
  have j := (continuousWithinAt_const (b := s)).prodMk
    (h.flat.continuousWithinAt.prodMk (h.left_local (Ioo_subset_Icc_self hs)))
  have q := (full_smooth (z := (s,T w,markerValue (T w) s)) sm h.size_pos.le h.upper safe).2.1
  have v : LeftSix w (fun x ↦ fullA (s,T x,markerValue (T x) s)) :=
    q.pack.continuousAt.comp_continuousWithinAt_of_eq j rfl
  have b := h.left_one o (Ioo_subset_Icc_self hs)
  have k := kernel8_smooth (x := (s,T w,markerValue (T w) s)) sm h.size_pos.le h.upper safe
  refine b.eq v ?_
  filter_upwards [h.near,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hs.2),
    j.tendsto.eventually k.2] with x hx sx safe'
  exact (h.regular.full hx.1 hs.1 (show s < x from sx).le sm hx.2.1 safe').2.1

/-- Limit of `Regular.initial_state`. -/
theorem Turn.end_initial_state (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Ioo 0 w) (d : ℕ) :
    stateW (some d) false nil s (T w) =
      ((six allCount (fun _ ↦ 1) s (T w)).cat
        (six blueCount (priced (gate d)) s (T w))).scale (T w) := by
  have l : s ∈ Icc 0 w := ⟨hs.1.le,hs.2.le⟩
  have m := (h.left_one o l).cat (h.left_gate o l d)
  refine (h.leftW o l (some d) false nil).eq (m.scale h.flat.continuousWithinAt) ?_
  filter_upwards [h.near,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hs.2)] with x hx le
  rw [h.regular.initial_state hx.1 hs.1.le (show s < x from le).le,scale_eq]

/-- Limit of `Regular.initial_parent`. -/
theorem Turn.end_initial_parent (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Ioo 0 w) (d : ℕ) :
    stateK (some d) false nil s (T w) =
      ((stateW (some d) false nil s (T w)).scale chosen.x).plus
        ((beginning d s (T w) (six allCount (fun _ ↦ 1) s (T w))).scale (T w)) := by
  have l : s ∈ Icc 0 w := ⟨hs.1.le,hs.2.le⟩
  have v (p : Weights) := h.left_shapes (hs.2.le.trans h.small) p
  have r := ((h.left_one o l).cat (v (lastPrices (gate d))).2.1).plus
    (v (wholePrices (labelObs (some d) false nil))).2.2
  have b := (h.leftW o l (some d) false nil).scale (continuousWithinAt_const (b := chosen.x))
  refine (h.leftK o l (some d) false nil).eq (b.plus (r.scale h.flat.continuousWithinAt)) ?_
  filter_upwards [h.near,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hs.2)] with x hx le
  exact h.regular.initial_parent hx.1 hs.1 (show s < x from le).le
    (hs.2.le.trans h.small) hx.2.1 d

/-- The undepthed empty label is the pure row, also at the turn size. -/
theorem Turn.end_blank (h : Turn T Y w D) (o : OffSite w (T w) (Y w)) (hs : s ∈ Ioo 0 w) :
    stateA none false nil s (T w) = pureSix s (T w) := by
  have l : s ∈ Icc 0 w := ⟨hs.1.le,hs.2.le⟩
  refine (h.leftA o l none false nil).eq
    (h.left_shapes (hs.2.le.trans h.small) chosen).1 ?_
  filter_upwards [h.near,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hs.2)] with x hx le
  rw [stateA,nil_test]
  exact (h.regular.small_shapes hx.1 hs.1 (show s < x from le).le
    (hs.2.le.trans h.small) hx.2.1).1

theorem blank_blue (s t : ℝ) : stateW none false nil s t = unitSix := by
  rw [stateW,nil_test]
  exact blank_six s t

theorem blank_parent (s t : ℝ) : stateK none false nil s t = unitSix := by
  have e : priced (iso nil) = iso nil := by
    funext a
    by_cases k : a = nil
    · subst a
      simp [priced,blue,Weights.price,Forest.mirror]
    simp [priced,iso,k]
  rw [stateK,nil_test,e]
  exact blank_six s t

theorem priced_one : priced (fun _ ↦ 1) = chosen.blue := by
  funext a
  simp [priced]

end
end Domino.Motif.Eight

/-! ## 2. The base law -/

namespace Domino.Motif.Eight.Arith
open Forest Weights Spatial
open Trajectory (actual)
noncomputable section

/-- The two actual full vectors at a marker and the turn size. -/
abbrev fullAt (s : ℝ) : Six := six allCount (fun _ ↦ 1) s actual.point.2.1
abbrev blueAt (s : ℝ) : Six := six blueCount chosen.blue s actual.point.2.1

variable {s : ℝ}

/-- One depth row. The incoming vector must be the gated blue vector of the same depth. -/
theorem depthStep_exact (hs : s ∈ Set.Ioo 0 actual.marker) (nz : redDiv actual.point.2.1 s ≠ 0)
    (d : ℕ) {Q P : Six} (hP : P = six blueCount (priced (gate d)) s actual.point.2.1) :
    depthStep (sliceSite s (fullAt s) Q) d (vec P) = statesAt s .nil (some d) := by
  subst hP
  have t := actual.cert.turn
  have o := actual.cert.off
  have w : vec (stateW (some d) false .nil s actual.point.2.1) =
      ((vec (fullAt s)).cat
        (vec (six blueCount (priced (gate d)) s actual.point.2.1))).scale actual.point.2.1 :=
    congrArg vec (t.end_initial_state o hs d)
  have r := t.end_red o hs (some d) false .nil
  have v : (stateA (some d) false .nil s actual.point.2.1).val =
      (chosen.J s actual.point.2.1 (stateW (some d) false .nil s actual.point.2.1)-
        chosen.cs s actual.point.2.1*anchored (some d) false .nil actual.point.2.1)/
        redDiv actual.point.2.1 s := by
    rw [eq_div_iff nz,mul_comm]
    exact r.value
  have x : vec (stateA (some d) false .nil s actual.point.2.1) =
      Arith.reroot chosen.y actual.point.2.1 (redR s actual.point.2.1)
        (anchored (some d) false .nil actual.point.2.1)
        (vec (stateW (some d) false .nil s actual.point.2.1)) := by
    rw [← vec_reroot,Eight.reroot,← v]
    exact congrArg vec r.restore_eq
  have p : vec (stateK (some d) false .nil s actual.point.2.1) =
      upOf coefR actual.point.2.1 (vec (stateW (some d) false .nil s actual.point.2.1))
        (((vec (fullAt s)).cat
            (lastOf coefR (localR (lastPrices (gate d))) (shapesR s actual.point.2.1))).plus
          (wholeOf coefR (localR (wholePrices (labelObs (some d) false .nil)))
            (shapesR s actual.point.2.1))) :=
    congrArg vec (t.end_initial_parent o hs d)
  unfold depthStep joinStep statesAt
  rw [Trip.mk.injEq]
  refine ⟨?_,?_,?_⟩
  · rw [x,w]
    rfl
  · rw [w]
    rfl
  rw [p,w]
  rfl

/-- Every depth row. The step from `d` to `d+1` is `gate_step`: the parent vector of the row `d` is the
gated vector that the next row reads. -/
theorem depth_exact (hs : s ∈ Set.Ioo 0 actual.marker) (nz : redDiv actual.point.2.1 s ≠ 0)
    (d : ℕ) : depth (sliceSite s (fullAt s) (blueAt s)) d = statesAt s .nil (some d) := by
  induction d with
  | zero =>
    change depthStep (sliceSite s (fullAt s) (blueAt s)) 0 (vec (blueAt s)) = _
    exact depthStep_exact hs nz 0 (by rw [gate_zero,priced_one])
  | succ d ih =>
    change depthStep (sliceSite s (fullAt s) (blueAt s)) (d+1)
      (depth (sliceSite s (fullAt s) (blueAt s)) d).K = _
    rw [ih]
    exact depthStep_exact hs nz (d+1) (P := stateK (some d) false .nil s actual.point.2.1)
      (by rw [stateK,gate_step])

/-- The open premise `BaseLaw`, proved. No cell, no menu and no sign is used. -/
theorem base_exact (hs : s ∈ Set.Ioo 0 actual.marker) (nz : redDiv actual.point.2.1 s ≠ 0) :
    BaseLaw s (fullAt s) (blueAt s) := by
  intro k _
  cases k with
  | none =>
    have a : vec (stateA none false .nil s actual.point.2.1) = vec (pureSix s actual.point.2.1) :=
      congrArg vec (actual.cert.turn.end_blank actual.cert.off hs)
    have b : vec (stateW none false .nil s actual.point.2.1) = vec unitSix :=
      congrArg vec (blank_blue s actual.point.2.1)
    have c : vec (stateK none false .nil s actual.point.2.1) = vec unitSix :=
      congrArg vec (blank_parent s actual.point.2.1)
    unfold statesAt
    rw [a,b,c]
    rfl
  | some d => exact depth_exact hs nz d

/-- With `blueAt s` fixed, `BaseLaw` forces the `empty` and `val` products to match those of `fullAt s`. -/
theorem base_forces (hs : s ∈ Set.Ioo 0 actual.marker) (nz : redDiv actual.point.2.1 s ≠ 0)
    {A : Six} (h : BaseLaw s A (blueAt s)) :
    A.empty*(blueAt s).empty = (fullAt s).empty*(blueAt s).empty ∧
      A.val*(blueAt s).val = (fullAt s).val*(blueAt s).val := by
  have n : Near (some 0) := show 0 < 5 by decide
  have e := (h (some 0) n).trans (base_exact hs nz (some 0) n).symm
  have pos : actual.point.2.1 ≠ 0 := actual.cert.turn.size_pos.ne'
  have a : actual.point.2.1*(A.empty*(blueAt s).empty) =
      actual.point.2.1*((fullAt s).empty*(blueAt s).empty) :=
    congrArg (fun v : Trip ℝ ↦ v.W.empty) e
  have b : actual.point.2.1*(A.val*(blueAt s).val) =
      actual.point.2.1*((fullAt s).val*(blueAt s).val) :=
    congrArg (fun v : Trip ℝ ↦ v.W.val) e
  exact ⟨mul_left_cancel₀ pos a,mul_left_cancel₀ pos b⟩

/-- The red divisor is nonzero at the three slices, without a table. The last term repeats the
proof of `Signed.red_flip` at a marker further right. -/
theorem red_three : redDiv actual.point.2.1 (19/100) ≠ 0 ∧ redDiv actual.point.2.1 (7/20) ≠ 0 ∧
    redDiv actual.point.2.1 (487/1000) ≠ 0 :=
  ⟨Signed.red_flip.1.ne,Signed.red_flip.2.ne',
    (red_pos_of_right actual.cert.turn.size_pos.le actual.cert.turn.upper (by norm_num)
      (by norm_num) (actual.cert.sharp_pin.2.trans (by norm_num))).ne'⟩

/-- `BaseLaw` at all three slices. There is no premise left. -/
theorem base_three : BaseLaw (19/100) (fullAt (19/100)) (blueAt (19/100)) ∧
    BaseLaw (7/20) (fullAt (7/20)) (blueAt (7/20)) ∧
    BaseLaw (487/1000) (fullAt (487/1000)) (blueAt (487/1000)) :=
  ⟨base_exact Bind.slices_inside.1 red_three.1,
    base_exact Bind.slices_inside.2.1 red_three.2.1,
    base_exact Bind.slices_inside.2.2 red_three.2.2⟩

end
end Domino.Motif.Eight.Arith
