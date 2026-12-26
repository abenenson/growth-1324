module

public import Growth1324.Lower.MarkedPairs.Grouping

/-! # Aligning scores of reflected blocks

Keep a common length rk of two words with (r+t) blocks of length k.
Slide the second by at most tk marks. This drops exactly tk marks
from each word independently of the winning shift. The number t can
be fixed after choosing an allowed loss per block.
-/
@[expose] public section
namespace Domino.Balance
open Finset
noncomputable section

/-- A bounded coordinate with equal sums on aligned blocks. -/
structure Regular (x : ℕ → ℝ) (m k : ℕ) (p B : ℝ) : Prop where
  bound : ∀ i < m*k, |x i| ≤ B
  block : ∀ j < m, ∑ i ∈ range k, x (j*k+i) = p

variable {x y : ℕ → ℝ} {m k : ℕ} {p B : ℝ}

theorem Regular.total (h : Regular x m k p B) {r : ℕ} (hr : r ≤ m) :
    ∑ i ∈ range (r*k), x i = r*p := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul, sum_range_add, ih (by omega), h.block r hr, Nat.cast_succ, add_mul,
      one_mul]

private theorem Regular.partialBlock (h : Regular x m k p B) (hB : 0 ≤ B)
    {q l : ℕ} (hq : q < m) (hl : l < k) :
    |(∑ i ∈ range (q*k+l), x i) - q*p| ≤ k*B := by
  rw [sum_range_add, h.total hq.le, add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range l, B := by
      apply sum_le_sum
      intro i hi
      apply h.bound
      have e := Nat.mul_le_mul_right k hq
      rw [Nat.succ_mul] at e
      have := mem_range.mp hi
      omega
    _ ≤ _ := by
      simp only [sum_const, card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl.le) hB

/-- At most two partial blocks perturb the sum over a sliding window. -/
theorem Regular.window {r t : ℕ} (h : Regular x (r+t) k p B) (hB : 0 ≤ B)
    {i : ℕ} (hi : i < r*k) :
    |(∑ j ∈ range (t*k), x (i+j)) - t*p| ≤ 2*k*B := by
  have hk : 0 < k := Nat.pos_of_ne_zero fun e ↦ by simp [e] at hi
  let q := i/k
  let l := i%k
  have hq : q < r := (Nat.div_lt_iff_lt_mul hk).mpr hi
  have hl : l < k := Nat.mod_lt _ hk
  have eq : q*k+l = i := Nat.div_add_mod' _ _
  have a := h.partialBlock hB (show q < r+t by omega) hl
  have b := h.partialBlock hB (show q+t < r+t by omega) hl
  rw [eq] at a
  rw [Nat.add_mul, show q*k+t*k+l = i+t*k by omega, sum_range_add, Nat.cast_add] at b
  rw [abs_le] at a b ⊢
  constructor <;> linarith

/-- Lower bound on the sum of one-coordinate scores over shifts `j < t*k`. -/
theorem average {r t : ℕ} (hx : Regular x (r+t) k p B)
    (hy : Regular y (r+t) k p B) (hB : 0 ≤ B) :
    -(r*k:ℝ)*(2*k*B*B) ≤
      ∑ j ∈ range (t*k), ∑ i ∈ range (r*k), x i * y (i+j) := by
  rw [sum_comm]
  have hterm (i : ℕ) (hi : i ∈ range (r*k)) :
      x i * (t*p) - 2*k*B*B ≤ ∑ j ∈ range (t*k), x i * y (i+j) := by
    rw [← mul_sum]
    have hxi := hx.bound i ((mem_range.mp hi).trans_le
      (Nat.mul_le_mul_right k (Nat.le_add_right _ _)))
    have hb := mul_le_mul hxi (hy.window hB (mem_range.mp hi)) (abs_nonneg _) hB
    rw [← abs_mul, abs_le] at hb
    linarith
  refine le_trans ?_ (sum_le_sum hterm)
  rw [sum_sub_distrib, ← sum_mul, hx.total (Nat.le_add_right _ _), sum_const, card_range,
    nsmul_eq_mul, Nat.cast_mul]
  have hn : 0 ≤ (r:ℝ)*t*p^2 := by positivity
  linarith


/-- With the window fixed before the word lengths, a single shift works
for the dot product of both coordinates. The case of empty mark lists
requires no shift. -/
theorem align (k : ℕ) {ε : ℝ} (he : 0 < ε) (hB : 0 ≤ B) :
    ∃ t : ℕ, 0 < t ∧ ∀ (r : ℕ) (x y u v : ℕ → ℝ) (p q : ℝ),
      Regular x (r+t) k p B → Regular y (r+t) k p B →
      Regular u (r+t) k q B → Regular v (r+t) k q B →
      ∃ j ≤ t*k, -(r:ℝ)*ε ≤
        ∑ i ∈ range (r*k), (x i * y (i+j) + u i * v (i+j)) := by
  obtain ⟨t,ht⟩ := exists_nat_gt (4*k*B*B/ε)
  have ht' : 0 < t := by exact_mod_cast (lt_of_le_of_lt (by positivity) ht : (0:ℝ) < t)
  refine ⟨t,ht',?_⟩
  intro r x y u v p q hx hy hu hv
  by_cases hk : k = 0
  · exact ⟨0,Nat.zero_le _,by simp [hk]; positivity⟩
  let score (j : ℕ) := ∑ i ∈ range (r*k), (x i * y (i+j) + u i * v (i+j))
  have havg : (∑ _j ∈ range (t*k), -(r:ℝ)*ε) ≤ ∑ j ∈ range (t*k), score j := by
    simp only [score, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_mul]
    have h := mul_le_mul_of_nonneg_left ((div_lt_iff₀ he).mp ht).le
      (by positivity : (0:ℝ) ≤ (r:ℝ)*k)
    linarith only [h, average hx hy hB, average hu hv hB]
  obtain ⟨j,hj,hscore⟩ := exists_le_of_sum_le
    ⟨0,mem_range.mpr (Nat.mul_pos ht' (Nat.pos_of_ne_zero hk))⟩ havg
  exact ⟨j,(mem_range.mp hj).le,hscore⟩


/-- A pair of score words with common coordinate totals per block. -/
structure Words (blocks width : ℕ) (B : ℝ) where
  x : ℕ → ℝ
  y : ℕ → ℝ
  u : ℕ → ℝ
  v : ℕ → ℝ
  p : ℝ
  q : ℝ
  hx : Regular x blocks width p B
  hy : Regular y blocks width p B
  hu : Regular u blocks width q B
  hv : Regular v blocks width q B

def Words.score (w : Words m k B) (r j : ℕ) : ℝ :=
  ∑ i ∈ range (r*k), (w.x i * w.y (i+j) + w.u i * w.v (i+j))

/-- Every fixed shift pays for a sum of exponential scores. The payment
can be reused once per shift even if the best shift varies with the term. -/
structure Match (r t k : ℕ) (B wanted available : ℝ) where
  count : ℕ
  words : Fin count → Words (r+t) k B
  weight : Fin count → ℝ
  nn : ∀ a, 0 ≤ weight a
  cover : wanted ≤ ∑ a, weight a
  check : ∀ j ≤ t*k,
    ∑ a, weight a * Real.exp ((words a).score r j) ≤ available

/-- Pass from a per-word alignment to a uniform scalar estimate. -/
theorem Match.bound {r t : ℕ} {b wanted available : ℝ} (hb : 1 < b)
    (choose : ∀ w : Words (r+t) k B, ∃ j ≤ t*k, -(r:ℝ)*Real.log b ≤ w.score r j)
    (a : Match r t k B wanted available) :
    wanted ≤ ((↑(t*k+1):ℝ)*available) * b^r := by
  have bp := zero_lt_one.trans hb
  have hsingle (i : Fin a.count) :
      a.weight i / b^r ≤ ∑ j ∈ range (t*k+1),
        a.weight i * Real.exp ((a.words i).score r j) := by
    obtain ⟨j,hj,h⟩ := choose (a.words i)
    refine le_trans ?_ (single_le_sum (f := fun j ↦
      a.weight i * Real.exp ((a.words i).score r j))
      (fun _ _ ↦ mul_nonneg (a.nn i) (Real.exp_pos _).le)
      (mem_range.mpr (Nat.lt_succ_of_le hj)))
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (a.nn i)
    have e := Real.exp_le_exp.mpr h
    rwa [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log bp] at e
  apply (div_le_iff₀ (pow_pos bp r)).mp
  refine le_trans (div_le_div_of_nonneg_right a.cover (pow_pos bp r).le) ?_
  simp only [div_eq_mul_inv, sum_mul] at hsingle ⊢
  refine (sum_le_sum (fun i _ ↦ hsingle i)).trans ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ _j ∈ range (t*k+1), available :=
      sum_le_sum fun j hj ↦ a.check j (Nat.le_of_lt_succ (mem_range.mp hj))
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]


open Transfer

/-- A finite repetition has mass on the two exterior shapes. For each pair
of interior shapes a separate family of words pays for their product using
the connector, allowing one common boundary charge C. -/
structure Repetition (z W B C : ℝ) (k r t : ℕ) where
  sizes : Finset ℕ
  left : Transfer.Vector
  right : Transfer.Vector
  ln : ∀ m ∈ sizes, ∀ p, 0 ≤ left m p
  rn : ∀ m ∈ sizes, ∀ p, 0 ≤ right m p
  large : (W^2)^r ≤ mass z sizes left right
  links : ∀ m ∈ sizes, ∀ n ∈ sizes, ∀ p q,
    Match r t k B (right m p * left n q) (C * connector z sizes p q)

/-- Sufficient finite tests for repeating a class. All choices of the
window are made before the number of repetitions is known. -/
theorem repeatable {z W : ℝ} (k : ℕ) (hB : 0 ≤ B)
    (build : ∀ t : ℕ, 0 < t → ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 0 < r →
      Nonempty (Repetition z W B C k r t)) : Repeatable z W := by
  intro b hb
  obtain ⟨t,ht,good⟩ := align k (Real.log_pos hb) hB
  obtain ⟨C,hc,data⟩ := build t ht
  let A := (↑(t*k+1):ℝ)*C
  have ap : 0 < A := by unfold A; positivity
  refine ⟨A,ap,?_⟩
  intro r hr
  obtain ⟨d⟩ := data r hr
  let D := A * b^r
  have bp := zero_lt_one.trans hb
  have dp : 0 < D := by unfold D; positivity
  let f : Factors z := {
    sizes := d.sizes
    left := fun n q ↦ d.left n q / D
    right := d.right
    ln := fun _ hn q ↦ div_nonneg (d.ln _ hn q) dp.le
    rn := d.rn
    link := by
      intro m hm n hn p q
      rw [← mul_div_assoc, div_le_iff₀ dp]
      refine ((d.links m hm n hn p q).bound hb (fun w ↦
        good r w.x w.y w.u w.v w.p w.q w.hx w.hy w.hu w.hv)).trans_eq ?_
      dsimp [D,A]
      ring }
  refine ⟨f,d.large.trans_eq ?_⟩
  change mass z d.sizes d.left d.right =
    D * mass z d.sizes (fun n q ↦ d.left n q / D) d.right
  unfold mass
  rw [mul_sum]
  apply sum_congr rfl
  intro n _
  rw [mul_left_comm, mul_sum _ _ D]
  apply congrArg
  apply sum_congr rfl
  intro q _
  field_simp

end
end Domino.Balance
