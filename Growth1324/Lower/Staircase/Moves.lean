module

public import Growth1324.Lower.Staircase.BoundaryCost
public import Growth1324.Lower.MarkedPairs.Endpoints

/-! # Soundness of periodic domino certificates

The branching test is local to two successive cells. It permits nonuniform
weights on the exposed staircase and discards illegal shuffles. The size
pair may vary with the period length. A polynomial loss in this length
does not change the growth rate.
-/
@[expose] public section
namespace Domino
open Finset
open scoped Classical
noncomputable section
attribute [local instance] fintypePerm
variable {m k n : ℕ} {b c : Bool}

/-- A choice of next shape and interleaving that passes the two-two test. -/
abbrev Move (m : ℕ) (b : Bool) (q : Grid n k c) :=
  {x : Shuffle m n k × Cell m b // LegalShuffle x.1 x.2.val q.val}

/-- A single legal staircase extension. -/
def advance (h : k ≤ n) (q : Grid n k c) (x : Move m b q) : Grid (m+n) m b :=
  ⟨x.val.1.merge x.val.2.val q.val,
    safe_merge _ _ _ h x.val.2.property.1 q.property.2.1 q.property.1 x.property,
    clean_merge _ _ _ x.val.2.property.1,
    fun hb ↦ straight_merge _ _ _ (x.val.2.property.2 hb)⟩

theorem advance_injective (h : k ≤ n) :
    Function.Injective (fun z : Σ q : Grid n k c, Move m b q ↦ advance h z.1 z.2) := by
  rintro ⟨q,⟨⟨s,p⟩,hs⟩⟩ ⟨v,⟨⟨t,u⟩,ht⟩⟩ e
  obtain ⟨e₁,e₂,e₃⟩ := s.unique p.val q.val (t := t) (p' := u.val) (q' := v.val)
    (congrArg Subtype.val e)
  have e₄ := Subtype.ext e₂
  have e₅ := Subtype.ext e₃
  subst t u v
  rfl

/-- Bounded scores on exposed states, indexed by total size. -/
structure Weight (k : ℕ) (c : Bool) where
  val : ∀ n, Grid n k c → ℝ
  nn : ∀ n q, 0 ≤ val n q
  cap : ∀ n q, val n q ≤ 1

def Weight.total (w : Weight k c) (n : ℕ) := ∑ q, w.val n q

/-- A pointwise lower estimate for the outgoing weighted degree. -/
def Branches (u : Weight k c) (v : Weight m b) (r : ℝ) : Prop :=
  ∀ n (h : k ≤ n) (q : Grid n k c),
    r * u.val n q ≤ ∑ x : Move m b q, v.val (m+n) (advance h q x)

theorem Branches.total {u : Weight k c} {v : Weight m b} {r : ℝ}
    (g : Branches u v r) (h : k ≤ n) : r * u.total n ≤ v.total (m+n) := by
  let f := fun z : Σ q : Grid n k c, Move m b q ↦ advance h z.1 z.2
  unfold Weight.total
  rw [mul_sum]
  refine (sum_le_sum (fun q _ ↦ g n h q)).trans ?_
  have e : (∑ q : Grid n k c, ∑ x : Move m b q, v.val (m+n) (advance h q x)) =
      ∑ z ∈ univ.image f, v.val (m+n) z := by
    rw [sum_image (advance_injective h).injOn, Fintype.sum_sigma]
  rw [e]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ ↦ v.nn _ z

theorem Weight.bound (u : Weight k c) (n : ℕ) : u.total n ≤ stanleyWilf1324^n := by
  calc
    _ ≤ ∑ _q : Grid n k c, (1 : ℝ) := sum_le_sum fun q _ ↦ u.cap _ q
    _ = Nat.card (Grid n k c) := by simp [Nat.card_eq_fintype_card]
    _ ≤ (avCount n : ℝ) := Nat.cast_le.mpr (grid_le c)
    _ ≤ _ := avCount_le_pow _

/-- Paired moves with the same exposed state space after each period. -/
structure Cycle (m k : ℕ) where
  first : Bool
  second : Bool
  u : Weight k first
  v : Weight m second
  a : ℝ
  b : ℝ
  pos : 0 < u.total k
  go_nn : 0 ≤ a
  nonneg : 0 ≤ b
  go : Branches u v a
  back : Branches v u b

theorem Cycle.rate (d : Cycle m k) : d.b * d.a ≤ stanleyWilf1324^(m+k) := by
  apply remove_boundary (C := stanleyWilf1324^k / d.u.total k) (pow_pos growth_pos _)
  intro r
  rw [div_mul_eq_mul_div, le_div_iff₀ d.pos, ← pow_mul, ← pow_add]
  refine le_trans ?_ (d.u.bound _)
  induction r with
  | zero => simp
  | succ r ih =>
    let n := k+(m+k)*r
    have h := d.go.total (show k ≤ n by unfold n; omega)
    have g := d.back.total (show m ≤ m+n by omega)
    rw [Nat.mul_succ, show k+((m+k)*r+(m+k)) = k+(m+n) by unfold n; omega,
      pow_succ', mul_assoc, mul_assoc]
    exact (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left ih d.go_nn).trans h) d.nonneg).trans g

/-- Periodic certificate. Each positive size supplies two local tests on legal shuffles. -/
structure DominoCertificate (target : ℝ) where
  C : ℝ
  degree : ℕ
  nonneg : 0 ≤ C
  tests : ∀ n : ℕ, 0 < n → ∃ m k : ℕ, m+k = n ∧
    ∃ d : Cycle m k, target^n ≤ C * (n:ℝ)^degree * (d.b*d.a)

/-- Uniform polynomial losses and the initial seed disappear in the limit. -/
theorem soundness {target : ℝ} (cert : DominoCertificate target) :
    target ≤ stanleyWilf1324 := by
  apply remove_polynomial (C := cert.C) (d := cert.degree) growth_pos
  intro n hn
  obtain ⟨m,k,rfl,d,h⟩ := cert.tests n hn
  exact h.trans (mul_le_mul_of_nonneg_left d.rate (mul_nonneg cert.nonneg (by positivity)))

end
end Domino
