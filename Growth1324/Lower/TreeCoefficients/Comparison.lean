module

public import Growth1324.Lower.TreeCoefficients.Program
public import Growth1324.Lower.IntegerSplit

@[expose] public section

namespace Growth1324.Lower.TreeCoefficients
open BlockRenewal MaskedJoins PositiveCircuit TreeGaps RoundedParents
noncomputable section
variable {n k m w : ℕ} {r : ℚ} {q : Fin k → Fraction}
    {d : Source n k w} {g : Graph n} {route : Routing w g.Wire}

namespace Program
variable {B : Library} {P : Program B n k w}

theorem routed (P : Program B n k w) (checked : d.check g route q = true)
    (v : Values B) (i : Index B) :
    P.lowered g v i = d.lowerEval q (P.inputs v) (P.coord.symm i) :=
  congrFun (Source.eval_preserved checked (P.inputs v)) (P.coord.symm i)

theorem compare [Finite (Index B)] {L : ReadingMap B} (hp : PriceOK (1-(r : ℝ)))
    (ok : P.Checks L r d) (checked : d.check g route q = true)
    {t : Table B} (ht : 0 ≤ t) (bounds : ∀ j, (q j).real ≤ P.parameters t j)
    (v : Values B) (hv : Inside v) :
    0 ≤ P.lowered g v ∧ P.lowered g v ≤ L.step hp t v := by
  have a : 0 ≤ P.inputs v := fun i => hv.1 (P.coord i)
  have l := discount_bounds hp.1.le hp.2 hv.1
  have le := Source.simultaneous checked a le_rfl bounds (ok.operands t v) l.1 l.2 hv.2
  refine ⟨fun i => g.eval_nonneg a (P.coord.symm i),fun i => ?_⟩
  have b := le (P.coord.symm i)
  rw [ok.output,P.coord.apply_symm_apply] at b
  exact b.trans (Label.output_le hp hv ht P.budget P.indices ok.primitive i)

theorem excludes (P : Program B n k w) {c : IntegerSplit.Data n} {z : g.Wire → ℕ}
    (pass : IntegerSplit.check g c z = true) (loss : 8+5*B.m ≤ c.loss)
    (v : Values B) (lower : ∀ i, (1/2 : ℝ)^(8+5*B.m) ≤ v i)
    (sup : P.lowered g v ≤ v) : False := by
  apply IntegerSplit.excludes_power g c z pass
  refine ⟨P.inputs v, fun j => ?_, fun j => ?_⟩
  · have h := sup (P.coord j)
    rw [lowered, Function.comp_apply, P.coord.symm_apply_apply] at h
    exact h
  · have h : (2 : ℝ)^(-(c.loss : ℤ)) = (1/2 : ℝ)^c.loss := by
      rw [zpow_neg,zpow_natCast,one_div,inv_pow]
    rw [h]
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) loss).trans (lower (P.coord j))
end Program

variable {hm : 2 ≤ m} {S : Finset Tree} {grid : Grid} {cutoff : ℕ}

def parameterCheck (grid : Grid) (r : ℚ) (cutoff : ℕ) (f : Fraction) :
    Address (trees hm S) → Prop
  | .inl a => f.rat ≤ a
  | .inr j => grid.Quote r m cutoff j.1.val j.2.val f.rat

theorem parameter_sound (lo : 1/4 ≤ (r : ℝ)) (hi : (r : ℝ) < 1/2)
    (root : rootCheck r grid.c = true) (f : Fraction) (a : Address (trees hm S))
    (check : parameterCheck grid r cutoff f a) :
    f.real ≤ Label.price (table hm S r) a := by
  cases a with
  | inl a =>
    change f.rat ≤ a at check
    change (f.rat : ℝ) ≤ (a : ℝ)
    exact_mod_cast check
  | inr j =>
    exact (Grid.Quote.sound lo hi root
      (show grid.Quote r m cutoff j.1.val j.2.val f.rat from check)).2

theorem table_nn (hm : 2 ≤ m) (S : Finset Tree) (p : ℝ) : 0 ≤ table hm S p :=
  fun _ => mul_nonneg (by positivity) (tsum_nonneg (term_nn _ _))

end
end Growth1324.Lower.TreeCoefficients
