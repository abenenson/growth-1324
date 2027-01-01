module

public import Growth1324.Forest.ProjectedEntropy.Limit

@[expose] public section

/-! Recovering projected blocks from their lengths. Conditional
subadditivity is proved by testing against the product of the individual
conditional weights after the lengths are revealed. -/

noncomputable section
open Finset Real
open scoped Classical
namespace Growth1324.Forest.ProjectedEntropy
open RowLaw Entropy

variable {N T : ℕ} (i : Fin 2)

abbrev Lengths (N T : ℕ) := Fin N → Fin (T+1)

def lengths (N T : ℕ) (z : Word 4 (N*T)) : Lengths N T :=
  fun j ↦ (delete i (block T j.val z)).1

def offset (d : Lengths N T) (k : ℕ) :=
  ∑ j ∈ range k, if h : j < N then (d ⟨j,h⟩).val else 0

theorem offset_eq (z : Word 4 (N*T)) {k : ℕ} (hk : k ≤ N) :
    offset (lengths i N T z) k = edge i T (pad z) k := by
  induction k with
  | zero => simp [offset, edge, rank]
  | succ k ih =>
    rw [edge_next, ← ih (by omega), offset, sum_range_succ, dite_eq_left (by omega)]
    rfl

def recover (a : Projected (N*T)) (d : Lengths N T) (j : Fin N) : Projected T :=
  ⟨d j, fun u ↦ pad a.2 (offset d j.val + u.val)⟩

theorem recover_eq (z : Word 4 (N*T)) (j : Fin N) :
    recover (delete i z) (lengths i N T z) j = delete i (block T j.val z) := by
  refine Sigma.ext ?_ ?_
  · rfl
  apply heq_of_eq
  funext u
  let x := pad z
  have hu : u.val < (piece i T x j.val).1.val := u.isLt
  have he : edge i T x j.val + u.val < rank i x (N*T) := by
    refine lt_of_lt_of_le ?_ (rank_mono i x (Nat.mul_le_mul_right T j.isLt))
    change _ < edge i T x (j.val+1)
    rw [edge_next]
    omega
  change pad (delete i z).2 (offset (lengths i N T z) j.val + u.val) = (piece i T x j.val).2 u
  rw [offset_eq i z j.isLt.le]
  change pad (pref (rank i x (N*T)) (stream i x)) (edge i T x j.val + u.val) = _
  rw [pad, dite_eq_left he, pref]
  exact (piece_letter i T x j.val u.val hu).symm.trans (by rw [pad, dite_eq_left hu]; rfl)

theorem blocks_injective (N T : ℕ) :
    Function.Injective (fun z : Word 4 (N*T) ↦ fun j : Fin N ↦ block T j.val z) := by
  intro z w h
  funext a
  have ht : 0 < T := by by_contra! hT; have := a.isLt; simp [Nat.eq_zero_of_le_zero hT] at this
  let j : Fin N := ⟨a.val / T, (Nat.div_lt_iff_lt_mul ht).mpr a.isLt⟩
  let u : Fin T := ⟨a.val % T, Nat.mod_lt _ ht⟩
  have e := congrFun (congrFun h j) u
  change pad z (j.val*T + u.val) = pad w (j.val*T + u.val) at e
  have ea : j.val*T + u.val = a.val := Nat.div_add_mod' a.val T
  simpa [ea, pad] using e

section Finite
variable {A B : Type} [Fintype A] [Fintype B]

def cells (f : A → B) (p : A → ℝ) (b : B) (a : A) := if f a = b then p a else 0

theorem cond_eq (f : A → B) (p : A → ℝ) :
    Entropy.cond (cells f p) = H p - H (push f p) := by
  unfold Entropy.cond Entropy.row
  rw [sum_sub_distrib]
  congr 1
  unfold H
  rw [sum_comm]
  simp [cells, apply_ite negMulLog]

def given (f : A → B) (p : A → ℝ) (b : B) (a : A) := cells f p b a / push f p b

omit [Fintype B] in
theorem given_nn (f : A → B) {p : A → ℝ} (hp : ∀ a, 0 ≤ p a) (b : B) (a : A) :
    0 ≤ given f p b a := by
  apply div_nonneg _ (push_nonneg f hp b)
  unfold cells
  split
  · exact hp a
  · exact le_rfl

omit [Fintype B] in
theorem given_sum (f : A → B) {p : A → ℝ} (hp : ∀ a, 0 ≤ p a) (b : B) :
    ∑ a, given f p b a ≤ 1 := by
  unfold given
  rw [← sum_div]
  exact div_le_one_of_le₀ le_rfl (push_nonneg f hp b)

omit [Fintype B] in
theorem given_pos (f : A → B) {p : A → ℝ} (hp : ∀ a, 0 ≤ p a) {a : A} (ha : 0 < p a) :
    0 < given f p (f a) a := by
  simp only [given, cells, ite_true]
  exact div_pos ha (ha.trans_le (le_push f hp a))

theorem given_loss (f : A → B) {p : A → ℝ} (hp : ∀ a, 0 ≤ p a) :
    ∑ a, p a * -log (given f p (f a) a) = H p - H (push f p) := by
  rw [H_eq, H_eq, sum_push f p (fun b ↦ log (push f p b)), ← sum_neg_distrib,
    ← sum_neg_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  rcases (hp a).eq_or_lt with e | e
  · simp [← e]
  simp only [given, cells, ite_true, log_div e.ne' (e.trans_le (le_push f hp a)).ne']
  ring

theorem injective_sum (f : A → B) (hf : Function.Injective f) (g : B → ℝ)
    (hg : ∀ b, 0 ≤ g b) : ∑ a, g (f a) ≤ ∑ b, g b := by
  rw [← sum_image hf.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun b _ _ ↦ hg b)

end Finite

variable (P : uniformLaws)

def residual (P : Law 4) (i : Fin 2) (T : ℕ) :=
  Entropy.cond (cells (delete i) (table P T))

theorem residual_eq (T : ℕ) :
    residual P i T = H (table P.val T) - H (imageLaw P i T) :=
  cond_eq _ _

def weight (N T : ℕ) (a : Projected (N*T)) (d : Lengths N T) (v : Fin N → Word 4 T) :=
  imageLaw P i (N*T) a *
    ∏ j, given (delete i) (table P.val T) (recover a d j) (v j)

def description (N T : ℕ) (z : Word 4 (N*T)) :=
  (delete i z, lengths i N T z, fun j : Fin N ↦ block T j.val z)

theorem weight_nn (a : Projected (N*T)) (d : Lengths N T) (v : Fin N → Word 4 T) :
    0 ≤ weight i P N T a d v :=
  mul_nonneg (image_nonneg P i _) (prod_nonneg fun _ _ ↦ given_nn _ (nonneg P.val) _ _)

theorem weight_mass (N T : ℕ) :
    ∑ z : Word 4 (N*T), weight i P N T (delete i z) (lengths i N T z)
      (fun j ↦ block T j.val z) ≤ (T + 1 : ℝ)^N := by
  have hi : Function.Injective (description i N T) :=
    fun _ _ h ↦ blocks_injective N T (congrArg (fun v ↦ v.2.2) h)
  refine (injective_sum _ hi (fun u ↦ weight i P N T u.1 u.2.1 u.2.2)
    (fun u ↦ weight_nn i P _ _ _)).trans ?_
  rw [Fintype.sum_prod_type]
  have hc : (Fintype.card (Lengths N T) : ℝ) = (T + 1 : ℝ)^N := by simp [Lengths]
  calc
    _ ≤ ∑ a, ∑ _ : Lengths N T, imageLaw P i (N*T) a := by
      refine sum_le_sum fun a _ ↦ ?_
      rw [Fintype.sum_prod_type]
      refine sum_le_sum fun d _ ↦ ?_
      dsimp only [weight]
      rw [← mul_sum, ← Fintype.prod_sum
        (fun j v ↦ given (delete i) (table P.val T) (recover a d j) v)]
      apply mul_le_of_le_one_right (image_nonneg P i a)
      apply prod_le_one₀
      · exact fun j _ ↦ sum_nonneg fun v _ ↦ given_nn (delete i) (nonneg P.val) (recover a d j) v
      exact fun j _ ↦ given_sum (delete i) (nonneg P.val) (recover a d j)
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul, hc, ← mul_sum, image_total, mul_one]

theorem residual_bound (N T : ℕ) :
    residual P i (N*T) ≤ N * (residual P i T + log (T + 1 : ℝ)) := by
  let G (v : Word 4 T) := given (delete i) (table P.val T) (delete i v) v
  let q (z : Word 4 (N*T)) := weight i P N T (delete i z) (lengths i N T z)
    (fun j ↦ block T j.val z)
  let c (z : Word 4 (N*T)) := -log (imageLaw P i (N*T) (delete i z)) +
    ∑ k ∈ range N, -log (G (block T k z))
  have hq (z) (hz : 0 < table P.val (N*T) z) : 0 < q z ∧ -log (q z) ≤ c z := by
    have hp : 0 < imageLaw P i (N*T) (delete i z) := hz.trans_le (le_push _ (nonneg P.val) _)
    have hj (j : Fin N) : 0 < G (block T j.val z) :=
      given_pos _ (nonneg P.val) (block_pos P j.isLt z hz)
    have ht := prod_pos (s := univ) (fun j _ ↦ hj j)
    have e : q z = imageLaw P i (N*T) (delete i z) * ∏ j : Fin N, G (block T j.val z) := by
      simp only [q, weight, recover_eq, G]
    rw [e, log_mul hp.ne' ht.ne', log_prod (fun j _ ↦ (hj j).ne')]
    refine ⟨mul_pos hp ht, ?_⟩
    unfold c
    rw [Finset.sum_range (fun k ↦ -log (G (block T k z))), sum_neg_distrib, neg_add]
  have h := cost_bound (nonneg P.val) (total P.val (N*T))
    (q := q) (fun _ ↦ weight_nn i P _ _ _) (by positivity : 0 < (T + 1 : ℝ)^N)
    (weight_mass i P N T) c hq
  have he : ∑ z, table P.val (N*T) z * -log (imageLaw P i (N*T) (delete i z)) =
      H (imageLaw P i (N*T)) := by
    rw [← sum_push (delete i) (table P.val (N*T)) (fun a ↦ -log (imageLaw P i (N*T) a))]
    simp only [imageLaw, H_eq, mul_neg, sum_neg_distrib]
  have hG : ∑ v, table P.val T v * -log (G v) = residual P i T := by
    rw [residual_eq]
    exact given_loss _ (nonneg P.val)
  simp only [c, mul_add, sum_add_distrib, he, log_pow] at h
  rw [across_blocks P N T (fun v ↦ -log (G v)), hG] at h
  rw [residual_eq]
  linarith only [h]

end Growth1324.Forest.ProjectedEntropy
