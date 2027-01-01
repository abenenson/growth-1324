module

public import Growth1324.Forest.ProjectedEntropy.Prefix

@[expose] public section

/-! A backward code. Each full window pays for its first letter given
the remaining letters. The last short suffix is given literally. -/

noncomputable section
open Filter Topology Finset Real
namespace Growth1324.Forest.ProjectedEntropy
open RowLaw Entropy
variable {s T : ℕ}

theorem cost_bound {A : Type} [Fintype A] {p q : A → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hm : ∑ a, p a = 1) (hq : ∀ a, 0 ≤ q a)
    {C : ℝ} (hc : 0 < C) (ht : ∑ a, q a ≤ C) (f : A → ℝ)
    (hf : ∀ a, 0 < p a → 0 < q a ∧ -log (q a) ≤ f a) :
    H p ≤ log C + ∑ a, p a * f a := by
  have h : ∑ a, q a / C ≤ 1 := by rw [← sum_div]; exact div_le_one_of_le₀ ht hc.le
  refine (H_le_cross hp hm (fun a ↦ div_nonneg (hq a) hc.le) h
    (fun a ha ↦ div_pos (hf a ha).1 hc)).trans ?_
  calc
    _ ≤ ∑ a, p a * (log C + f a) := by
      apply sum_le_sum
      intro a _
      rcases (hp a).eq_or_lt with e | e
      · simp [← e]
      rw [log_div (hf a e).1.ne' hc.ne', neg_sub, sub_eq_add_neg]
      exact mul_le_mul_of_nonneg_left (add_le_add_right (hf a e).2 _) e.le
    _ = _ := by simp only [mul_add, sum_add_distrib, ← sum_mul, hm, one_mul]

theorem cost_nonneg {A : Type} [Fintype A] {p : A → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hm : ∑ a, p a ≤ 1) (a : A) : 0 ≤ -log (p a) :=
  neg_nonneg.mpr (log_nonpos (hp a) ((single_le_sum (fun b _ ↦ hp b) (mem_univ a)).trans hm))

theorem pad_pref {k n : ℕ} [NeZero k] (z : Word k n) : pref n (pad z) = z := by
  ext j
  simp [pad, pref]

def kernel (R : Law 2) (s : ℕ) (w : Word 2 (s+1)) : ℝ :=
  table R (s+1) w / table R s (Fin.tail w)

variable {R : Law 2}

theorem kernel_nn (R : Law 2) (w : Word 2 (s+1)) : 0 ≤ kernel R s w :=
  div_nonneg (nonneg R _) (nonneg R _)

theorem kernel_sum (hR : RowLaw.Stationary R) (v : Word 2 s) :
    ∑ a, kernel R s (Fin.cons a v) ≤ 1 := by
  simp only [kernel, Fin.tail_cons, ← sum_div, (arrays hR).dropFirst]
  exact div_le_one_of_le₀ le_rfl (nonneg _ _)

theorem kernel_pos (hR : RowLaw.Stationary R) (w : Word 2 (s+1))
    (h : 0 < table R (s+1) w) : 0 < kernel R s w := by
  apply div_pos h
  rw [← (arrays hR).dropFirst]
  refine lt_of_lt_of_le ?_ (single_le_sum (f := fun a ↦ table R (s+1) (Fin.cons a (Fin.tail w)))
    (fun _ _ ↦ nonneg _ _) (mem_univ (w 0)))
  rwa [Fin.cons_self_tail]

theorem kernel_loss (hR : RowLaw.Stationary R) (s : ℕ) :
    ∑ w, table R (s+1) w * -log (kernel R s w) = Entropy.h (table R) s := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (s+1) ↦ Fin 2)),
    Fintype.sum_prod_type_right]
  unfold Entropy.h Entropy.cond
  refine sum_congr rfl fun v _ ↦ ?_
  rw [row_eq, (arrays hR).dropFirst]
  refine sum_congr rfl fun a _ ↦ ?_
  simp only [Fin.consEquiv_apply, kernel, Fin.tail_cons]
  rcases (nonneg R (Fin.cons a v)).eq_or_lt with e | e
  · simp [← e]
  have hv := kernel_pos hR _ e
  simp only [kernel, Fin.tail_cons] at hv
  have nz : table R s v ≠ 0 := fun ez ↦ by simp [ez] at hv
  rw [log_div e.ne' nz, neg_sub]

def win (s : ℕ) (x : W 2) (j : ℕ) := pref s (shift j x)

theorem win_succ (s : ℕ) (x : W 2) (j : ℕ) :
    win s (shift 1 x) j = win s x (j+1) := by
  funext a
  simp [win, pref, shift, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem backwards (hR : RowLaw.Stationary R) (s n : ℕ) :
    ∃ q : Word 2 n → ℝ, (∀ z, 0 ≤ q z) ∧ (∑ z, q z) ≤ 1 ∧
      ∀ x : W 2, (∀ j < n - s, 0 < table R (s+1) (win (s+1) x j)) →
        0 < q (pref n x) ∧ -log (q (pref n x)) ≤ s * log 2 +
          ∑ j ∈ range (n - s), -log (kernel R s (win (s+1) x j)) := by
  induction n with
  | zero =>
    refine ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, by simp, fun x _ ↦ ⟨one_pos, ?_⟩⟩
    simpa using mul_nonneg (Nat.cast_nonneg (α := ℝ) s) (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  | succ n ih =>
    by_cases l : n < s
    · let A := Word 2 (n+1)
      have hc : (Fintype.card A : ℝ) = (2 : ℝ)^(n+1) := by simp [A, Word]
      refine ⟨fun _ ↦ ((2:ℝ)^(n+1))⁻¹, fun _ ↦ by positivity, ?_, fun x _ ↦ ⟨by positivity, ?_⟩⟩
      · rw [sum_const, card_univ, nsmul_eq_mul, hc, mul_inv_cancel₀ (by positivity)]
      · have le : n + 1 ≤ s := l
        rw [Nat.sub_eq_zero_of_le le, range_zero, sum_empty, add_zero, log_inv, neg_neg, log_pow]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast le : ((n+1 : ℕ) : ℝ) ≤ s)
          (log_nonneg (by norm_num))
    obtain ⟨q, hq, hm, h⟩ := ih
    let cut : Word 2 n → Word 2 s := fun v a ↦ v ⟨a.val, by omega⟩
    refine ⟨fun z ↦ q (Fin.tail z) * kernel R s (Fin.cons (z 0) (cut (Fin.tail z))),
      fun z ↦ mul_nonneg (hq _) (kernel_nn _ _), ?_, ?_⟩
    · rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) ↦ Fin 2)),
        Fintype.sum_prod_type_right]
      simp only [Fin.consEquiv_apply, Fin.tail_cons, Fin.cons_zero, ← mul_sum]
      exact le_trans (sum_le_sum fun v _ ↦ mul_le_of_le_one_right (hq v)
        (kernel_sum hR (cut v))) hm
    intro x hx
    have ht : Fin.tail (pref (n+1) x) = pref n (shift 1 x) := by
      funext a
      change x (a.val + 1) = x (1 + a.val)
      rw [Nat.add_comm]
    have hw : Fin.cons (pref (n+1) x 0) (cut (pref n (shift 1 x))) = win (s+1) x 0 := by
      funext a
      cases a using Fin.cases with
      | zero => simp [win, pref, shift]
      | succ j => simp [cut, win, pref, shift, Nat.add_comm]
    have hk := kernel_pos hR _ (hx 0 (by omega))
    obtain ⟨hp, hb⟩ := h (shift 1 x) (fun j hj ↦ by rw [win_succ]; exact hx _ (by omega))
    simp only [ht, hw]
    refine ⟨mul_pos hp hk, ?_⟩
    rw [log_mul hp.ne' hk.ne', show n + 1 - s = n - s + 1 by omega, sum_range_succ']
    simp_rw [win_succ] at hb
    linarith only [hb]

theorem tally_cost (x : W 2) (n : ℕ) (g : Word 2 s → ℝ) :
    ∑ w, tally (cyl w) x n * g w = ∑ j ∈ range n, g (win s x j) := by
  classical
  simp only [tally, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sum_eq_single (win s x j)]
  · rw [mark, Set.indicator_of_mem (show shift j x ∈ cyl (win s x j) from rfl), one_mul]
  · intro w _ ne
    rw [mark, Set.indicator_of_notMem (show shift j x ∉ cyl w from fun e ↦ ne (Eq.symm e)),
      zero_mul]
  · simp

variable (P : uniformLaws) (i : Fin 2)

theorem window_support (a : Projected T) (ha : 0 < imageLaw P i T a)
    (j : ℕ) (hj : j < a.1.val - s) :
    0 < table (Q P i) (s+1) (win (s+1) (pad a.2) j) := by
  let w := win (s+1) (pad a.2) j
  have hp : 0 < occ a w := by
    unfold occ tally
    refine lt_of_lt_of_le ?_ (single_le_sum (fun k _ ↦
      (mark_bounds (cyl w) (shift k (pad a.2))).1) (mem_range.mpr hj))
    rw [mark, Set.indicator_of_mem (show shift j (pad a.2) ∈ cyl w from rfl)]
    exact one_pos
  have he : 0 < expected P.val i T w := by
    rw [← image_occ]
    exact (mul_pos ha hp).trans_le (single_le_sum (f := fun b ↦ imageLaw P i T b * occ b w)
      (fun b _ ↦ mul_nonneg (image_nonneg P i b) (by
        unfold occ tally
        exact sum_nonneg fun _ _ ↦ (mark_bounds _ _).1)) (mem_univ a))
  obtain ⟨e, h, _, eq⟩ := occurrence_bound i T P (s+1)
  rw [eq] at he
  exact pos_of_mul_pos_right ((h w).trans_lt (sub_pos.mp he)) (by positivity : (0:ℝ) ≤ T / 2)

theorem upper (T s : ℕ) :
    H (imageLaw P i T) ≤ log (T + 1 : ℝ) + s * log 2 +
      T / 2 * Entropy.h (table (Q P i)) s := by
  have hr := stationary_Q P i
  choose q hn hm hb using backwards hr s
  let g : Word 2 (s+1) → ℝ := fun w ↦ -log (kernel (Q P i) s w)
  let f : Projected T → ℝ := fun a ↦ s * log 2 + ∑ w, occ a w * g w
  have hc : ∑ a : Projected T, q a.1.val a.2 ≤ T + 1 := by
    rw [Fintype.sum_sigma]
    exact (sum_le_sum fun m _ ↦ hm m.val).trans (by simp)
  have hf (a : Projected T) (ha : 0 < imageLaw P i T a) :
      0 < q a.1.val a.2 ∧ -log (q a.1.val a.2) ≤ f a := by
    have h := hb a.1.val (pad a.2) (window_support P i a ha)
    rw [pad_pref] at h
    unfold f occ
    rw [tally_cost, Nat.add_sub_cancel]
    exact h
  refine (cost_bound (image_nonneg P i) (image_total P i T)
    (fun a : Projected T ↦ hn a.1.val a.2) (by positivity) hc f hf).trans ?_
  simp only [f, mul_add, sum_add_distrib, ← sum_mul, image_total, one_mul, mul_sum, ← mul_assoc]
  rw [← add_assoc, sum_comm]
  refine add_le_add le_rfl ?_
  simp_rw [← sum_mul, image_occ]
  rw [← kernel_loss hr, mul_sum]
  obtain ⟨e, he, _, eq⟩ := occurrence_bound i T P (s+1)
  refine sum_le_sum fun w _ ↦ ?_
  rw [eq, ← mul_assoc]
  have hg : 0 ≤ g w := by
    have h := cost_nonneg (fun a ↦ kernel_nn (Q P i) (Fin.cons a (Fin.tail w)))
      (kernel_sum hr (Fin.tail w)) (w 0)
    rwa [Fin.cons_self_tail] at h
  exact mul_le_mul_of_nonneg_right (sub_le_self _ (he w)) hg

end Growth1324.Forest.ProjectedEntropy
