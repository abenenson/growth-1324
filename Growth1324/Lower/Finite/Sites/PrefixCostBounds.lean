module

public import Growth1324.Lower.Finite.Prefixes.PrefixCosts
public import Growth1324.Lower.Finite.Prefixes.IntervalCosts

/-! # Directed bounds on signed prefix bills

Each subtraction needs an upper product for a lower bill and a lower
product for an upper bill. The endpoint used for the continuation
depends on the sign of the corresponding bound on the earlier bill.
-/
@[expose] public section
namespace Domino.Motif
open Finset Forest Predictor Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
open scoped Classical
noncomputable section

variable {κ : Type} [Fintype κ] {m : Menu} {B : Prices κ}
variable {g : ℕ} {r : ℝ} {t : Frozen m} {c : Chain t}
variable {A : Assignment m B} {w : κ → ℝ}

def lowProduct (a l h : ℝ) := a * (if 0 ≤ a then l else h)
def highProduct (a l h : ℝ) := a * (if 0 ≤ a then h else l)

/-- All tests concern the seed or a chosen label. Opposite endpoint
rounding in the two sums is allowed independently on each term. -/
structure BillBounds (A : Assignment m B) (w : κ → ℝ) (g : ℕ) (r : ℝ) where
  lo : Code → ℝ
  hi : Code → ℝ
  left : Code → ℕ → ℝ
  right : Code → ℕ → ℝ
  seed : lo [] ≤ B.budget A.seed * w A.seed ∧ B.budget A.seed * w A.seed ≤ hi []
  paths : ∀ p i, A.pick p = some i → ∀ k ∈ A.prior p,
    let R := run (Cuts.rate g) (den g r) (Jump.suffix p (max 1 k))
    left p k ≤ R ∧ R ≤ right p k
  lower : ∀ p i, A.pick p = some i →
    lo p ≤ B.budget i * w i -
      ∑ k ∈ A.prior p, highProduct (hi (p.take k)) (left p k) (right p k)
  upper : ∀ p i, A.pick p = some i →
    B.budget i * w i -
      (∑ k ∈ A.prior p, lowProduct (lo (p.take k)) (left p k) (right p k)) ≤ hi p

namespace BillBounds
variable (D : BillBounds A w g r) (hr : SmallRoot g r)

theorem directed {a b x l h y : ℝ} (v : a ≤ x ∧ x ≤ b) (u : l ≤ y ∧ y ≤ h) (hy : 0 ≤ y) :
    lowProduct a l h ≤ x*y ∧ x*y ≤ highProduct b l h := by
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right v.1 hy)
    unfold lowProduct
    split
    · exact mul_le_mul_of_nonneg_left u.1 (by assumption)
    · exact mul_le_mul_of_nonpos_left u.2 (le_of_not_ge (by assumption))
  · refine (mul_le_mul_of_nonneg_right v.2 hy).trans ?_
    unfold highProduct
    split
    · exact mul_le_mul_of_nonneg_left u.2 (by assumption)
    · exact mul_le_mul_of_nonpos_left u.1 (le_of_not_ge (by assumption))

include hr in
theorem sound (p : Code) (active : p = [] ∨ A.pick p ≠ none) :
    let x := A.weight w (Cuts.rate g) (den g r) p
    D.lo p ≤ x ∧ x ≤ D.hi p := by
  induction p using WellFounded.induction (measure (fun q : Code ↦ q.length)).wf with
  | h p ih =>
    by_cases nil : p = []
    · subst p
      simpa [Assignment.weight,A.seed_value w] using D.seed
    obtain ⟨i,pick⟩ := Option.ne_none_iff_exists'.mp (active.resolve_left nil)
    let X := A.weight w (Cuts.rate g) (den g r)
    let Y (k : ℕ) := run (Cuts.rate g) (den g r) (Jump.suffix p (max 1 k))
    have term (k : ℕ) (hk : k ∈ A.prior p) :
        lowProduct (D.lo (p.take k)) (D.left p k) (D.right p k) ≤ X (p.take k) * Y k ∧
        X (p.take k) * Y k ≤ highProduct (D.hi (p.take k)) (D.left p k) (D.right p k) := by
      obtain ⟨lt,hk'⟩ := mem_filter.mp hk
      rw [mem_range] at lt
      have a : p.take k = [] ∨ A.pick (p.take k) ≠ none :=
        hk'.imp (fun h ↦ by rw [h,List.take_zero]) id
      have h : (p.take k).length < p.length := by rw [List.length_take]; omega
      exact directed (ih _ h a) (D.paths _ _ pick k hk) (Wider.paths_nn hr _ _)
    dsimp only
    rw [Assignment.weight,ite_eq_right nil,A.prefix_bill w hr pick]
    exact ⟨(D.lower _ _ pick).trans (sub_le_sub_left (sum_le_sum fun k hk ↦ (term k hk).2) _),
      (sub_le_sub_left (sum_le_sum fun k hk ↦ (term k hk).1) _).trans (D.upper _ _ pick)⟩

/-- Use zero for an unlisted or skipped mark, including a skipped
singleton. Its seed is already included in the base amount. -/
def increment (q : ℝ) (p : Code) := q + if A.pick p = none then 0 else D.lo p

include hr in
theorem increment_le {p : Code} (len : 0 < p.length) {q : ℝ}
    (le : q ≤ coefficient g r p) :
    D.increment q p ≤ coefficient g r p + A.debit (Cuts.rate g) (den g r) w p := by
  apply add_le_add le
  change (if A.pick p = none then 0 else D.lo p) ≤ _
  split
  · rename_i h
    rw [A.debit_zero _ _ _ len h]
  · rename_i h
    have a := (D.sound hr p (.inr h)).1
    rwa [Assignment.weight,ite_eq_right (List.ne_nil_of_length_pos len)] at a
-- For a small root, the unit and seed bounds and the checks on picked nonempty labels yield the ledger.
include hr in
theorem ledger (q : Code → ℝ)
    (unit : c.b ≤ 1 + coefficient g r [])
    (seed : c.a ≤ 1 + coefficient g r [] + D.lo [])
    (checked : ∀ f ∈ m.labels, f ≠ .nil → ∀ i, A.pick (Context.code f) = some i →
      q (Context.code f) ≤ coefficient g r (Context.code f) ∧
      0 ≤ q (Context.code f) + D.lo (Context.code f)) :
    Ledger A w g r c := by
  have start : D.lo [] ≤ A.start w := by rw [A.seed_value]; exact D.seed.1
  refine ⟨unit,seed.trans (add_le_add le_rfl start),?_⟩
  intro f hf ne i pick
  obtain ⟨le,pos⟩ := checked f hf ne i pick
  have len : 0 < (Context.code f).length := by
    rw [Context.code_length]; cases f <;> simp_all only [nodes,ne_eq,not_true_eq_false,Nat.succ_pos]
  have h := D.increment_le hr len le
  rw [increment,pick,ite_eq_right (Option.some_ne_none _)] at h
  exact pos.trans h

end BillBounds
end
end Domino.Motif
