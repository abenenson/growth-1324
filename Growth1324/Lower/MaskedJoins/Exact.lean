module

public import Growth1324.Lower.MaskedJoins.Series

@[expose] public section

namespace Growth1324.Lower.MaskedJoins.ReadingMap
open BlockRenewal TreeGaps Growth1324.Forest.Trace
open scoped ENNReal Classical
noncomputable section
variable {B : Library} (L : ReadingMap B) {A H : Forest} {h p : ℝ}

def initialSeries (h : ℝ) (I : Index B) : Series B :=
  fun J => ENNReal.ofReal (h^I.val.length) *
    live h [] (L.forest I.val) (L.row [] J) (stops [] J) false

theorem primitive_sum (hp : p < 1) (v : Values B) (I : Index B) :
    BlockRenewal.C L.test p v I = total v (L.initialSeries (1-p) I) := by
  let P : List (Index B) × Bits → Prop := fun z => IsPrimitive L.test I z.1 z.2
  let w : List (Index B) × Bits → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (projectedV B p I.val (shapes z.1) z.2) * pay (nn v) z.1
  change (∑' z : Subtype P, w z.val) = _
  rw [← vol_sub,vol,tsum_prod',total]
  apply tsum_congr
  intro J
  unfold initialSeries live vol
  simp only [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro s
  by_cases e : IsPrimitive L.test I J s
  · have a := (L.initial I J s).mp e
    have j : Join (L.forest I.val) (L.forest (shapes J)) s := join_iff.mpr a.1.1.1
    simp only [P,w,ite_eq_left e,ite_eq_left a,L.projected_price p hp I J j,
      ENNReal.ofReal_mul (pow_nonneg (sub_pos.mpr hp).le _)]
    rw [mul_comm]
    rfl
  · simp [P,e,← L.initial]

variable [Finite (Index B)]

theorem build_zero (hh : PriceOK h) (ih : L.Smaller h A H) :
    Represented h (L.close h A H []) := by
  have b : Built h (fun v => ∑' i : Index B, nn v i * total v (L.peel h A H (L.forest i.val))) :=
    Built.sum (F := fun i v => nn v i * total v (L.peel h A H (L.forest i.val))) hh
      (fun i => (Built.input i).mul (L.build_peel hh ih _) hh)
  by_cases e : A = []
  · refine b.congr ?_
    intro v hv
    simp only [L.eliminate_zero hh.1,L.return_factor hh.1.le hh.2 hv.1 hv.2,ite_eq_left e,one_mul]
  · refine (Built.factor.mul b hh).congr ?_
    intro v hv
    simp only [L.eliminate_zero hh.1,L.return_factor hh.1.le hh.2 hv.1 hv.2,ite_eq_right e]

theorem build_close (hh : PriceOK h) (ih : L.Smaller h A H) (S : Forest) :
    Represented h (L.close h A H S) := by
  rw [funext (L.eliminate hh.1 A H S)]
  exact (L.build_peel hh ih S).add ((L.build_zero hh ih).scale hh (loop_nn hh.1.le A S)) hh

theorem build_state (hh : PriceOK h) (A H S : Forest) (q : Bool) :
    Represented h (L.remnant h A H S q) := by
  induction eq : size (A ++ H) using Nat.strong_induction_on generalizing A H S q with
  | ind n ih =>
    have sm : L.Smaller h A H := by
      intro I K lt T r
      exact ih _ (lt.trans_eq eq) I K T r rfl
    rw [funext (L.resume (h := h) (p := q) A H S)]
    exact (L.build_base hh sm S q).add ((L.build_close hh sm S).scale hh (permit_nn A S)) hh

theorem build_initial (hh : PriceOK h) (I : Index B) :
    Represented h (L.initialSeries h I) := by
  have sm : L.Smaller h [] (L.forest I.val) := fun _ _ _ _ _ => L.build_state hh _ _ _ _
  have ne : [] ++ L.forest I.val ≠ [] := by simpa [forest] using I.property.1
  unfold initialSeries
  simp only [live_split (Or.inl ne)]
  exact ((L.build_open hh sm [] false).add (L.build_close hh sm []) hh).scale hh
    (pow_nonneg hh.1.le _)

/-- A finite expression for the full numerator on the original coordinates.
The equality is before attachment of the trailing geometric factor. -/
theorem exact_formula (hp : PriceOK (1-p)) (I : Index B) :
    Built (1-p) (fun v => BlockRenewal.C L.test p v I) :=
  Built.congr (L.build_initial hp I) (fun v _ => L.primitive_sum (sub_pos.mp hp.1) v I)

end
end Growth1324.Lower.MaskedJoins.ReadingMap
