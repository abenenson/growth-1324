module

public import Growth1324.Lower.MaskedJoins.Recurrence

@[expose] public section

namespace Growth1324.Lower.MaskedJoins
open BlockRenewal PositiveCircuit VectorSupport
noncomputable section
variable {B : Library} [Finite (Index B)] {L : ReadingMap B} {p : ℝ}
    {n k m : ℕ} {d : Source n k m} {g : Graph n}
    {r : Routing m g.Wire} {q : Fin k → Fraction}

theorem price_ok (lo : 1/4 ≤ p) (hi : p < 1/2) : PriceOK (1-p) := by
  constructor <;> linarith

/-- All numerical comparisons use the same coordinates on both sides.
The graph can share common subexpressions. Its checks concern local
instructions, routing of 32-term expansions and output references. -/
structure Bound (D : Data L p) {hp : PriceOK (1-p)}
    (W : Wiring hp (L.output hp) d) (g : Graph n) (q : Fin k → Fraction) : Prop where
  first : ∀ {v}, Inside v → FirstCut L hp v
  admissible : AlignedTransfer.Admissible L.test p (L.alpha hp)
  regular : (D.approx hp).Regular
  monotone : Increasing (D.approx hp)
  witnesses : Nonempty (Support (D.approx hp))
  exactSource : ∀ t v i, d.exactEval (W.parameters t) (W.inputs v) i =
    L.step hp t v (W.coord i)
  loweredSource : ∀ v i, W.lowered g v i = d.lowerEval q (W.inputs v) (W.coord.symm i)
  comparison : ∀ v, Inside v → 0 ≤ W.lowered g v ∧ W.lowered g v ≤ L.step hp D.limit v
  alternative : Solution (D.approx hp) (W.lowered g) ∨ 1 / p^2 < Growth1324.Forest.Strip.L
  strict : (¬ ∃ v, Inside v ∧ (∀ i, (1/2 : ℝ)^(8+5*B.m) ≤ v i) ∧
    0 ≤ W.lowered g v ∧ W.lowered g v ≤ v) → 1 / p^2 < Growth1324.Forest.Strip.L

theorem Wiring.exactStep {hp : PriceOK (1-p)} (W : Wiring hp (L.output hp) d)
    (t : Table B) (v : Values B) (i : Fin n) :
    d.exactEval (W.parameters t) (W.inputs v) i = L.step hp t v (W.coord i) :=
  (W.exact_eval t v i).trans (L.output_eq hp t v _)

theorem Wiring.lowerStep {hp : PriceOK (1-p)} (W : Wiring hp (L.output hp) d)
    (check : d.check g r q = true) (v : Values B) (i : Index B) :
    W.lowered g v i = d.lowerEval q (W.inputs v) (W.coord.symm i) :=
  congrFun (Source.eval_preserved check (W.inputs v)) (W.coord.symm i)

theorem Wiring.below {hp : PriceOK (1-p)} (W : Wiring hp (L.output hp) d)
    {t : Table B} (check : d.check g r q = true)
    (bounds : ∀ j, (q j).real ≤ W.parameters t j) (v : Values B) (hv : Inside v) :
    0 ≤ W.lowered g v ∧ W.lowered g v ≤ L.step hp t v := by
  obtain ⟨a,b⟩ := W.compare hv check bounds
  exact ⟨a,fun i => (b i).trans_eq (L.output_eq hp t v i)⟩

theorem Data.alternative (D : Data L p) (X : D.Expansion)
    (lo : 1/4 ≤ p) (hi : p < 1/2) {hp : PriceOK (1-p)}
    {G : Values B → Values B}
    (low : ∀ v, Inside v → 0 ≤ G v ∧ G v ≤ L.step hp D.limit v) :
    Solution (D.approx hp) G ∨ 1 / p^2 < Growth1324.Forest.Strip.L := by
  rcases le_or_gt Growth1324.Forest.Strip.L (1 / p^2) with rate | rate
  · exact .inl ((D.support hp X).supersolution (D.regular hp) (D.increasing_step hp)
      lo hi rate (fun v h => low v ((L.inside hp).mp h)))
  · exact .inr rate

end
end Growth1324.Lower.MaskedJoins
