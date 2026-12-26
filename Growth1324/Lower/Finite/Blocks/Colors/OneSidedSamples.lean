module

public import Growth1324.Lower.Finite.Blocks.Colors.JoinSum
public import Growth1324.Lower.Finite.Blocks.Columns.ColumnTest
public import Growth1324.Lower.Finite.Matching.OneJoin

/-! # From separate one-sided samples to the physical operator

The outgoing sample uses the probability weight of its column.
The incoming comparison uses a nonnegative weight `q`, which
can be the physical column mass. The two sides can use different record
types. Given the price and potential bounds, separate domination of nonnegative tests yields the joint bound.
-/
@[expose] public section
namespace Domino.Motif.Column
open Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
open Finset Real
noncomputable section

structure View (α γ ι : Type) where
  key : α → γ
  word : α → List ι
  delay : α → ℕ
  credit : α → ℝ

variable {α β γ ι : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype ι]
variable {g k : ℕ} {r σ C : ℝ} {B : Prices ι} {M : Code → ι → ℝ}
variable (A : Reverse.Stream α k) (D : Reverse.Stream β k)
variable (x : View α γ ι) (y : View β γ ι)

def View.Dom (z d : ℝ) (M : Code → ι → ℝ) (p : γ → ℝ) (side : γ → List Forest) :=
  ∀ F : γ → List ι → ℝ, (∀ t w, 0 ≤ F t w) →
    (∑ i, A.mass i * exp (x.credit i) * F (x.key i) (x.word i)) ≤
      ∑ a, p a * tally M z d (side a) (F a)

def View.net (σ : ℝ) (k : ℕ) (i : α) :=
  x.credit i + (loss (x.delay i) k (x.word i) : ℝ) * log σ

def directScore (B : Prices ι) (k i : ℕ) (a : α) (b : β) :=
  scoreAt B (x.word a) (y.word b) (x.delay a + i) (y.delay b + (k-1-i))

omit [Fintype α] [Fintype β] [Fintype γ] [Fintype ι] in
theorem pair_le (B : Prices ι) (hs : 0 < σ) (hs' : σ ≤ 1) (k : ℕ) (a : α) (b : β) :
    exp (Reverse.gross (k := k) (x.net σ k) (y.net σ k) (directScore x y B k) a b) ≤
      exp (x.credit a) * exp (y.credit b) * markValue B σ (x.word a) (y.word b) := by
  have h := trim B (x.word a) (y.word b) hs.le hs' (x.delay a) (y.delay b) k
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (by positivity))
  simp only [Reverse.gross,View.net,directScore,windowScore,exp_add,exp_nat_mul,exp_log hs,
    pow_add]
  ring

theorem projected (hr : SmallRoot g r) (hm : ∀ p, B.Row (Cuts.rate g) (den g r) p (M p))
    (hs : 0 < σ) (hs' : σ ≤ 1)
    {p q H : γ → ℝ} {l u : γ → List Forest}
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) (hq : ∀ i, 0 ≤ q i)
    (hx : x.Dom A (Cuts.rate g) (den g r) M p l)
    (hy : y.Dom D (Cuts.rate g) (den g r) M q u)
    (hH : ∀ i, 0 < H i)
    (pay : ∀ i, (∑ j, priced B M (Cuts.rate g) (den g r) σ (l i) (u j) *
      q j * H j) ≤ C * H i) :
    (∑ a, ∑ b, A.mass a * D.mass b *
      exp (Reverse.gross (k := k) (x.net σ k) (y.net σ k) (directScore x y B k) a b) *
      H (y.key b) / H (x.key a)) ≤ C := by
  let F (i : γ) (w : List ι) :=
    ∑ j, (q j * H j / H i) * tally M (Cuts.rate g) (den g r) (u j) (markValue B σ w)
  have nn (i : γ) (w : List ι) : 0 ≤ F i w :=
    sum_nonneg fun j _ ↦ mul_nonneg (div_nonneg (mul_nonneg (hq j) (hH j).le) (hH i).le)
      (tally_nn M hr hm _ (fun v ↦ markValue_nn B hs.le w v))
  refine le_trans ?_ ((hx F nn).trans ?_)
  · refine sum_le_sum fun a _ ↦ ?_
    have t := hy (fun j v ↦ (H j / H (x.key a)) * markValue B σ (x.word a) v)
      (fun j v ↦ mul_nonneg (div_nonneg (hH j).le (hH _).le) (markValue_nn B hs.le _ _))
    have e := mul_le_mul_of_nonneg_left t (mul_nonneg (A.nonneg a) (exp_pos (x.credit a)).le)
    refine le_trans ?_ (e.trans_eq ?_)
    · rw [mul_sum]
      refine sum_le_sum fun b _ ↦ ?_
      refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pair_le x y B hs hs' k a b)
          (mul_nonneg (A.nonneg a) (D.nonneg b))) (hH _).le) (hH _).le) ?_
      exact le_of_eq (by ring)
    · simp only [tally_scale,F,mul_div_assoc,mul_assoc]
  · rw [← one_mul C,← ht,sum_mul]
    refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hp i)
    simp only [F,tally_all,labels_eq]
    apply le_trans _ ((div_le_iff₀ (hH i)).mpr (pay i))
    rw [Finset.sum_div]
    exact (sum_congr rfl fun j _ ↦ by ring).le

end
end Domino.Motif.Column
