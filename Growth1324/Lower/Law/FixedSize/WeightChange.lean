module

public import Growth1324.Lower.Law.Descents
public import Growth1324.Lower.Law.PairCorrection

/-! # Five depths and four child types in the log change of weights -/
@[expose] public section
namespace Domino.Motif
open Checker.Direct.Cuts Forest Finset Real
noncomputable section

namespace Twig

/-- Indices of internal vertices in the order of the four prices. -/
def kind (c f : Forest) : Fin 4 :=
  if c = .nil then (if f = .nil then 0 else 1) else if c = leaf then 2 else 3

def cost : Fin 4 → ℝ := ![log (1/y), log (1/(x+j)), log (1/(x+e)), log (1/x)]

def tag (p : Forest) (i : Fin 4) : ℝ :=
  match p.mirror with
  | .nil => 0
  | .node c f => if kind c f = i then 1 else 0

def product : Forest → ℝ
  | .nil => 1
  | .node c f => blue c * product c * product f

def reference (p : Pair) := shuffles p * product p.1 * product p.2

end Twig

namespace Twig

theorem internal_cost (p : Forest) :
    (∑ i, cost i * tag p i) = - log (blue p) := by
  unfold tag blue
  cases p.mirror with
  | nil => simp [price]
  | node c f =>
    simp only [mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true]
    rw [price]
    by_cases hc : c = .nil
    · by_cases hf : f = .nil
      · simp [kind,hc,hf,cost,basic,y]
      · simp [kind,hc,hf,cost,basic]
    · by_cases h : c = leaf
      · subst c
        simp [kind,leaf,cost,basic]
      · simp [kind,hc,h,cost,basic]

theorem product_pos (f : Forest) : 0 < product f := by
  induction f with
  | nil => exact zero_lt_one
  | node c f h k => exact mul_pos (mul_pos (price_pos _) h) k

theorem reference_nn (p : Pair) : 0 ≤ reference p :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (product_pos _).le) (product_pos _).le

theorem symmetric (p : Pair) : reference p.swap = reference p := by
  unfold reference shuffles
  simp only [Prod.fst_swap,Prod.snd_swap]
  rw [Domino.mirror_count (cell p.2 rfl),Domino.mirror_twice,mul_right_comm]

end Twig

namespace Menu
variable (m : Menu)

abbrev Listed := ↥(m.labels.erase Forest.nil)
abbrev Term := Fin 4 ⊕ (Fin 5 × (m.Listed ⊕ m.Listed))

/-- The depth condition is inclusive. In the mirrored list the event
uses the full right sibling forest. -/
def event (c p : Forest) : m.Term → ℝ :=
  Sum.elim (Twig.tag c) fun a ↦
    if a.1.val ≤ lastDepth c then
      Sum.elim (fun u ↦ Rates.censored u.val p.mirror)
        (fun u ↦ Rates.exactMark u.val p.mirror) a.2
    else 0

def counts (i : m.Term) := events (fun c p ↦ m.event c p i)
def countsBoth (i : m.Term) (p : Pair) := m.counts i p.1 + m.counts i p.2

end Menu

namespace Frozen
variable {m : Menu} (t : Frozen m)

def cost : m.Term → ℝ :=
  Sum.elim Twig.cost fun a ↦
    Sum.elim (fun u ↦ (t.rates a.1.val).toll u.val)
      (fun u ↦ (t.rates a.1.val).adjust u.val) a.2

private theorem one_depth (d : Fin 5) (p : Forest) :
    (∑ u : m.Listed, (t.rates d.val).toll u.val * Rates.censored u.val p) +
    (∑ u : m.Listed, (t.rates d.val).adjust u.val * Rates.exactMark u.val p) =
      t.bonus p d.val := by
  rw [t.bonus_disjoint,← Rates.signed_eq,Rates.signed,sum_add_distrib]
  conv_rhs => lhs; rw [← sum_coe_sort]
  conv_rhs => rhs; rw [← sum_coe_sort]
  simp only [mul_comm (Rates.censored _ _),
    mul_comm (Rates.exactMark _ _)]
  rfl

theorem local_cost (c p : Forest) :
    (∑ i, t.cost i * m.event c p i) =
      - log (Twig.blue c) + t.charge p.mirror (lastDepth c) := by
  rw [Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) (Twig.internal_cost c) ?_
  rw [Fintype.sum_prod_type,t.five,← Fin.sum_univ_eq_sum_range
    (fun d ↦ if d ≤ lastDepth c then t.bonus p.mirror d else 0)]
  refine sum_congr rfl fun d _ ↦ ?_
  by_cases h : d.val ≤ lastDepth c
  · simpa only [cost,Menu.event,Sum.elim_inl,Sum.elim_inr,Fintype.sum_sum_type,
      ite_eq_left h] using t.one_depth d p.mirror
  · simp [Menu.event,h]

theorem forest_cost (f : Forest) :
    (∑ i, t.cost i * m.counts i f) =
      -log (Twig.product f) + events (fun c p ↦ t.charge p.mirror (lastDepth c)) f := by
  induction f with
  | nil => simp [Menu.counts,events,Twig.product]
  | node c f hc hf =>
    have e (i : m.Term) : m.counts i (.node c f) =
        m.event c f i + m.counts i c + m.counts i f := rfl
    simp only [e,mul_add,sum_add_distrib,t.local_cost,hc,hf,Twig.product,events]
    have h : 0 < Twig.blue c := Twig.price_pos _
    rw [log_mul (mul_pos h (Twig.product_pos c)).ne' (Twig.product_pos f).ne',
      log_mul h.ne' (Twig.product_pos c).ne']
    ring

def baseline (z τ : ℝ) := log (z*t.base/τ)
def marked (z τ : ℝ) (p : Pair) :=
  t.baseline z τ * size p + ∑ i, t.cost i * m.countsBoth i p

def before (f : Forest) := exp (t.scanLog initial (Context.gaps f.mirror))
def mass (z : ℝ) (p : Pair) := z^size p * shuffles p * t.before p.1 * t.before p.2

theorem change (p : Pair) {z τ : ℝ} (hz : 0 < z) (ht : 0 < τ) :
    t.marked z τ p = log (z/τ) * size p +
      (t.scanLog initial (Context.gaps p.1.mirror) - log (Twig.product p.1)) +
      (t.scanLog initial (Context.gaps p.2.mirror) - log (Twig.product p.2)) := by
  rw [marked,baseline,log_div (mul_pos hz t.positive).ne' ht.ne',log_mul hz.ne' t.positive.ne',
    log_div hz.ne' ht.ne',t.log_rates,t.log_rates]
  simp only [Menu.countsBoth,mul_add,sum_add_distrib,t.forest_cost,size,Nat.cast_add]
  ring

/-- Tilting the reference mass at `τ` gives the mass at `z` with first-child rates before each vertex
on the two ordinary shuffled forests. -/
theorem reweight (p : Pair) {z τ : ℝ} (hz : 0 < z) (ht : 0 < τ) :
    τ^size p * Twig.reference p * exp (t.marked z τ p) = t.mass z p := by
  rw [t.change p hz ht,exp_add,exp_add,mul_comm (log _),exp_nat_mul,
    exp_log (div_pos hz ht),div_pow,exp_sub,exp_sub,exp_log (Twig.product_pos _),
    exp_log (Twig.product_pos _),mass,before,before,Twig.reference]
  have h := Twig.product_pos p.1
  have k := Twig.product_pos p.2
  field_simp

end Frozen
end
end Domino.Motif
