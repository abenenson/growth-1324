module

public import Growth1324.Lower.Analytic.Slope.Test.RateLogarithms

/-! # Common rate-table binding for all five depths and the head -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory
open Station Set
noncomputable section

open Spatial Finset Weights

/-- Rates are integer numerators with a common denominator of 10^16. -/
abbrev Ticks := Bool → Forest → ℕ → ℤ

variable {m : Menu} {f : Frozen m} {t : Ticks}

/-- Covers virtual entries too, so the last edge of a promotion chain is fixed. -/
structure Binds (f : Frozen m) (t : Ticks) : Prop where
  base : f.base = base8
  table : ∀ c u, u ∈ m.labels → ∀ d ∈ range 5, f.rate c u d = (t c u d : ℝ) / 10^16

def fromTicks (t : Ticks) (d : ℕ) (u : Forest) : Prices8 8 :=
  ⟨logTicks (t true u d) (t true (promote u) d),
   logTicks (t false u d) (t true u d)⟩

def rowGuard (t : Ticks) (d : ℕ) (u : Forest) :=
  ratioGuard (t true u d) (t true (promote u) d) &&
  ratioGuard (t false u d) (t true u d)
/-- For a listed label and depth, `Binds` and the row guard give enclosures for both log ratios. -/
theorem priceFromTicks (hf : Binds f t) {d : ℕ} {u : Forest}
    (h : Listed f d u) (g : rowGuard t d u = true) :
    PricesFit f (fromTicks t d u) d u := by
  have l : u ∈ m.labels := (mem_erase.mp h.2).2
  have k := m.closed u l
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp g
  constructor
  · rw [hf.table true u l d h.1,hf.table true _ k d h.1,div_div_div_cancel_right₀ (by norm_num)]
    exact logSound a
  rw [hf.table false u l d h.1,hf.table true u l d h.1,div_div_div_cancel_right₀ (by norm_num)]
  exact logSound b

def offset8 := Real.log (reciprocal8 * base8 / actual.point.2.1) - 1/10^8

def leafCharge (t : Ticks) := Real.log ((t false leaf 0 : ℝ) / 13962428658110000)

theorem offsetFixed (h : Binds f t) : beta8 f actual.point.2.1 = offset8 := by
  rw [beta8,Frozen.baseline,h.base,offset8]

theorem leafFixed (h : Binds f t) : f.bonus leaf 0 = leafCharge t := by
  have e : leaf ∈ m.labels := m.singleton
  rw [Frozen.bonus,← Real.log_div (f.actual_pos _ _).ne' f.positive.ne',
    (f.known e).1,h.table false leaf e 0 (by decide),h.base,base8,
    div_div_div_cancel_right₀ (by norm_num),leafCharge]

def headWeights (b j : ℝ) : Weights :=
  let g := localCost b
  let a := g chosen.x
  let l := g (chosen.x+chosen.j)
  let u := g (chosen.x+chosen.e)
  let n := 2*b - Real.log chosen.y
  ⟨a,l-a + chosen.j*b,g chosen.y-l + chosen.a*b,
   u-a + chosen.e*n,
   g (chosen.x+chosen.h)-a + chosen.h*(3*b - Real.log chosen.y - Real.log chosen.c),
   g (chosen.x+chosen.b)-a + chosen.b*(3*b - Real.log chosen.d + j),
   g chosen.c-u + chosen.i*n,g chosen.d-l + chosen.o*(2*b)⟩

/-- The only menu-dependent scalar here is the exact single leaf at depth zero. -/
def tickHead (t : Ticks) (r : ℝ) :=
  let x := axisLine r
  Eight.pack (finitePart offset8 (headWeights offset8 (leafCharge t)) x.1 x.2.1 (fullA x) (fullW x))
/-- Binding the table identifies the frozen debit source with the head computed from its ticks. -/
theorem headFixed (h : Binds f t) : debitSource f = tickHead t := by
  unfold debitSource
  rw [offsetFixed h]
  funext r
  rw [Function.comp_apply,knownPart]
  change Eight.pack (finitePart offset8 (headWeights offset8 (f.bonus leaf 0)) _ _ _ _) = _
  rw [leafFixed h]
  rfl

theorem leafBound (g : ratioGuard (t false leaf 0) 13962428658110000 = true) :
    Bound (logTicks (t false leaf 0) 13962428658110000) (leafCharge t) := by
  simpa only [leafCharge,Int.cast_ofNat] using logSound g

end
end Domino.Motif.Eight.Trajectory
