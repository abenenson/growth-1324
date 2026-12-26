module

public import Growth1324.Lower.MarkedPairs.Alignment
public import Growth1324.Lower.MarkedPairs.Endpoints
public import Growth1324.Lower.JoiningCell.Integers.ExponentialBound

/-! # From integer tests to alignment of products

Each paid endpoint uses a representative's budget and two scores.
A fixed shift pairs endpoints. The boundary coefficient can depend
on that shift, whereas the weight to be covered cannot.
-/
@[expose] public section
namespace Domino.Endpoint
open Finset Checker Balance
noncomputable section

/-- The representative pays for all incoming mass, including earlier jumps. -/
def Fits (a : Rows) (i : ℕ) (m : Mark) : Prop :=
  a.mass i ≤ (m.budget:ℝ)/scale ∧ a.x i = (m.x:ℝ)/100000000 ∧
    a.y i = (m.y:ℝ)/100000000

theorem paid_score {a b : Rows} {i j : ℕ} {m n : Mark} {v : ℕ}
    (hm : Fits a i m) (hn : Fits b j n) (h : pair m n v = true) :
    score a b i j ≤ (v:ℝ)/scale := by
  have e : a.x i * b.x j + a.y i * b.y j = (dot m n:ℝ)/scale := by
    rw [hm.2.1, hm.2.2, hn.2.1, hn.2.2]
    unfold dot scale
    push_cast
    ring
  rw [score, e]
  refine le_trans ?_ (pair_sound h)
  exact mul_le_mul_of_nonneg_right (mul_le_mul hm.1 hn.1 (b.mass_nn j)
    ((a.mass_nn i).trans hm.1)) (Real.exp_pos _).le

/-- A kernel after the endpoint difference transform. The only comparisons
against exponentials are integer tests between paid representatives. -/
structure Table (a b : Rows) where
  K : ℕ → ℕ → ℝ
  left : ∀ i j, (∑ k ∈ range i, a.step i k * K k j) ≤ K i j
  right : ∀ i j, (∑ k ∈ range j, b.step j k * K i k) ≤ K i j
  test : ∀ i j, a.paid i → b.paid j →
    ∃ m n v, Fits a i m ∧ Fits b j n ∧ pair m n v = true ∧ (v:ℝ)/scale ≤ K i j

variable {a b : Rows} {k r t : ℕ} {B : ℝ}

theorem Table.pays (u : Table a b) (i j : ℕ) : score a b i j ≤ u.K i j := by
  refine propagate a b _ u.left u.right ?_ i j
  intro i j hi hj
  obtain ⟨_,_,_,hm,hn,h,le⟩ := u.test i j hi hj
  exact (paid_score hm hn h).trans le

/-- A pair of lists of endpoints with matching block totals. -/
structure Trace (a b : Rows) (blocks k : ℕ) (B : ℝ) where
  l : ℕ → ℕ
  r : ℕ → ℕ
  p : ℝ
  q : ℝ
  hx : Regular (a.x ∘ l) blocks k p B
  hy : Regular (b.x ∘ r) blocks k p B
  hu : Regular (a.y ∘ l) blocks k q B
  hv : Regular (b.y ∘ r) blocks k q B

def Trace.words {m : ℕ} (d : Trace a b m k B) : Words m k B :=
  ⟨_,_,_,_,d.p,d.q,d.hx,d.hy,d.hu,d.hv⟩

/-- A path contributes the product of the transformed entries along its
retained part. The factor `c` must make the retained mass product cover `w`. -/
theorem Table.path (u : Table a b) (d : Trace a b (r+t) k B) (j : ℕ)
    {w c : ℝ} (hc : 0 ≤ c)
    (hw : w ≤ c * ∏ i ∈ range (r*k), a.mass (d.l i) * b.mass (d.r (i+j))) :
    w * Real.exp (d.words.score r j) ≤
      c * ∏ i ∈ range (r*k), u.K (d.l i) (d.r (i+j)) := by
  refine (mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le).trans ?_
  rw [mul_assoc, Words.score, Real.exp_sum, ← prod_mul_distrib]
  apply mul_le_mul_of_nonneg_left _ hc
  apply prod_le_prod₀
  · intro i _
    exact mul_nonneg (mul_nonneg (a.mass_nn _) (b.mass_nn _)) (Real.exp_pos _).le
  exact fun i _ ↦ u.pays _ _

/-- It suffices to bound an ordinary sum of products at each shift. -/
def Table.toMatch (u : Table a b) {N : ℕ} (d : Fin N → Trace a b (r+t) k B)
    (w : Fin N → ℝ) (c : ℕ → Fin N → ℝ) {wanted available : ℝ}
    (hn : ∀ i, 0 ≤ w i) (cover : wanted ≤ ∑ i, w i)
    (hc : ∀ j ≤ t*k, ∀ i, 0 ≤ c j i)
    (hw : ∀ j ≤ t*k, ∀ i, w i ≤ c j i * ∏ l ∈ range (r*k),
      a.mass ((d i).l l) * b.mass ((d i).r (l+j)))
    (sum : ∀ j ≤ t*k, (∑ i, c j i * ∏ l ∈ range (r*k),
      u.K ((d i).l l) ((d i).r (l+j))) ≤ available) :
    Match r t k B wanted available where
  count := N
  words i := (d i).words
  weight := w
  nn := hn
  cover := cover
  check j hj := (sum_le_sum fun i _ ↦
    u.path (d i) j (hc j hj i) (hw j hj i)).trans (sum j hj)

end
end Domino.Endpoint
