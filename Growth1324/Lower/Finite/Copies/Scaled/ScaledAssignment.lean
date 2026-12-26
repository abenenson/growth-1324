module

public import Growth1324.Lower.Finite.Sites.SharedNetwork
public import Growth1324.Lower.Finite.Copies.Scaled.ProvedStep

/-! # The assignment over scaled copies

The assignment, its table and its bills are used without change. Each
paid label picks a copy whose code is the label itself. The seed is an empty
copy with the source budget. At a paid label the table holds one atom, so the
bill subtracts the weighted ordinary extension from the weighted budget, using the weighted seed at length one.

Site discounts are functions of the copy. They return the paid amounts exactly,
also when those were rounded on their own at each site.
-/
@[expose] public section
namespace Domino.Motif
open Finset Forest Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Copy
open Checker.Direct.Cuts.Jump Transport Transport.Gibbs
open scoped Classical
noncomputable section

variable {ι τ κ : Type} {m : Menu} {b : Prices ι} {B : Prices κ} {g : ℕ} {r : ℝ}

/-- One copy per paid label, and an empty copy with the source budget as seed. -/
def copyAssignment (K : Prices.Copies r b τ) (seed : τ) (empty : K.shape seed = [])
    (same : K.budget seed = b.budget (K.src seed)) (pos : 0 < b.budget (K.src seed))
    (pick : Code → Option τ)
    (fits : ∀ {p t}, pick p = some t →
      K.shape t = p ∧ ∃ f ∈ m.labels, f ≠ .nil ∧ Context.code f = p)
    (live : ∀ {t}, pick [1] = some t → 0 < K.budget t) : Assignment m K.prices where
  seed := seed
  empty := empty
  pos := pos.trans_eq same.symm
  pick := pick
  valid h := by
    obtain ⟨e,hf⟩ := fits h
    subst e
    exact ⟨K.assigned _,hf⟩
  live h := live h

namespace Assignment

/-- The row at a paid label is one atom. -/
theorem table_paid (A : Assignment m B) (z d : ℝ) {p : Code} {i : κ} (h : A.pick p = some i) :
    A.table z d p = B.atom i := by
  rw [A.equation,update,h]

/-- For a paid label of length other than one, the comparator is the weighted ordinary extension of the
same table, subtracted in full, and nothing is added to the budget. -/
theorem debit_paid [Fintype κ] (A : Assignment m B) (z d : ℝ) (w : κ → ℝ) {p : Code} {i : κ}
    (h : A.pick p = some i) (long : p.length ≠ 1) :
    A.debit z d w p =
      B.budget i * w i - ∑ x, Prices.step z d p (A.table z d) x * w x := by
  rw [debit,ite_eq_right long]
  simp only [sub_mul,sum_sub_distrib]
  rw [A.table_paid z d h]
  simp [Prices.atom,ite_mul]

/-- At length one the comparator is the seed. -/
theorem debit_single [Fintype κ] (A : Assignment m B) (z d : ℝ) (w : κ → ℝ) {p : Code} {i : κ}
    (h : A.pick p = some i) (one : p.length = 1) :
    A.debit z d w p = B.budget i * w i - B.budget A.seed * w A.seed := by
  rw [debit,ite_eq_left one,A.table_paid z d h,start]
  simp [Prices.atom,ite_mul]

/-- The same bill in the amounts paid at one site. -/
theorem debit_amount [Fintype κ] (A : Assignment m B) (z d : ℝ) {trial : κ → ℝ}
    (P : Prices.SitePay B trial) {p : Code} {i : κ} (h : A.pick p = some i)
    (long : p.length ≠ 1) :
    A.debit z d P.discount p =
      P.amount i - ∑ x, Prices.step z d p (A.table z d) x * P.discount x := by
  rw [A.debit_paid z d _ h long,P.paid_eq]

variable [Fintype τ] {K : Prices.Copies r b τ} (A : Assignment m K.prices)

/-- **The table over scaled copies is paid for.** The hypotheses are the
root test and the original tests of the sources, for every ordered pair of codes. -/
theorem copy_pays (hr : SmallRoot g r) (test : b.Checked (rate g) (den g r)) (p q : Code) :
    K.prices.charge (A.table (rate g) (den g r) p) (A.table (rate g) (den g r) q) ≤
      paired (rate g) (den g r) p q :=
  K.rows_paid hr test (A.rows _ _ p) (A.rows _ _ q)

/-- Two paid labels, each at its own copy. -/
theorem copy_pair (z d : ℝ) {p q : Code} {s t : τ} (hs : A.pick p = some s)
    (ht : A.pick q = some t) :
    K.prices.charge (A.table z d p) (A.table z d q) =
      K.budget s * K.budget t * Real.exp (b.score (K.src s) (K.src t)) := by
  rw [A.table_paid z d hs,A.table_paid z d ht,K.charge_pair]

end Assignment

/-- Per-copy amounts supply the discount of a site proof. The ledger and
the local plans for that discount stay hypotheses, since prices do not imply
them. The trial value is positive, so a copy with budget zero is covered. -/
def SiteProof.of_amounts [Fintype κ] {A : Assignment m B} {t : Frozen m} {X point : κ → ℝ}
    {a : Fin 80}
    (P : Prices.SitePay B (fun i ↦ Network.trial (X i - site a) (point i)))
    (localTable : Frozen m) (common : SameRates localTable t) (chain : Chain localTable)
    (feasible : ∀ i, point i ∈ Transport.box) (ledger : Ledger A P.discount g r chain)
    (plans : Plans A P.discount g r chain) : SiteProof A g r t X a where
  localTable := localTable
  common := common
  chain := chain
  discount := P.discount
  point := point
  feasible := feasible
  pay _ := P.pay (Real.exp_pos _).le
  ledger := ledger
  plans := plans

end
end Domino.Motif
