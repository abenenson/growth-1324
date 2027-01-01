module

public import Growth1324.Forest.ProjectedEntropy.Windows

@[expose] public section

/-! Pool the internal windows of many consecutive projected blocks.
Test the count vector against a fixed loss, with no sample normalization. -/

noncomputable section
open Finset Real Filter Topology
namespace Growth1324.Forest.ProjectedEntropy
open RowLaw Entropy

variable {N T s k : ℕ} (P : uniformLaws) (i : Fin 2)

def block (T k : ℕ) {n : ℕ} (z : Word 4 n) := pref T (shift (k*T) (pad z))

theorem block_mean (hk : k < N) (g : Word 4 T → ℝ) :
    ∑ z, table P.val (N*T) z * g (block T k z) = ∑ v, table P.val T v * g v := by
  refine shifted P.property.1 _ (k*T) ?_ g
  intro x
  funext j
  have he : k*T+j.val < N*T :=
    (Nat.add_lt_add_left j.isLt _).trans_le (by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hk)
  simp [block, pref, shift, pad, he]

theorem block_pos (hk : k < N) (z : Word 4 (N*T)) (hz : 0 < table P.val (N*T) z) :
    0 < table P.val T (block T k z) := by
  classical
  let g : Word 4 T → ℝ := fun v ↦ if v = block T k z then 1 else 0
  have h := block_mean P hk g
  have e : ∑ v, table P.val T v * g v = table P.val T (block T k z) := by simp [g, mul_ite]
  rw [← e, ← h]
  refine lt_of_lt_of_le ?_ (single_le_sum (f := fun w ↦ table P.val (N*T) w * g (block T k w))
    (fun w _ ↦ mul_nonneg (nonneg _ _) (by unfold g; split <;> simp)) (mem_univ z))
  simpa [g] using hz

theorem across_blocks (N T : ℕ) (g : Word 4 T → ℝ) :
    ∑ z, table P.val (N*T) z * (∑ k ∈ range N, g (block T k z)) =
      N * ∑ v, table P.val T v * g v := by
  simp only [mul_sum]
  rw [sum_comm, ← mul_sum]
  exact (sum_congr rfl fun k hk ↦ block_mean P (mem_range.mp hk) g).trans
    (by rw [sum_const, card_range, nsmul_eq_mul])

theorem charge_sum (hs : 0 < s) {μ : Projected T → ℝ} (hn : ∀ a, 0 ≤ μ a)
    (hm : ∑ a, μ a = 1) (x : W 4) (k n : ℕ) :
    ∑ l ∈ range n, charge μ i x l (l+s) k ≤
      (T + s - 1 : ℝ) * -log (μ (piece i T x k)) := by
  let A := (range n).filter fun l ↦ l < edge i T x (k+1) ∧ edge i T x k < l+s ∧
    0 < (piece i T x k).1.val
  have hsub : A ⊆ Ico (edge i T x k - (s-1)) (edge i T x (k+1)) := by
    intro l hl
    obtain ⟨_, h, h', _⟩ := mem_filter.mp hl
    exact mem_Ico.mpr ⟨by omega, h⟩
  have hc := card_le_card hsub
  rw [Nat.card_Ico, edge_next] at hc
  have hb : A.card + 1 ≤ T + s := by have := (piece i T x k).1.isLt; omega
  have hr : (A.card : ℝ) + 1 ≤ T + (s : ℝ) := by exact_mod_cast hb
  unfold charge
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mpr hr) (cost_nonneg hn hm.le _)

def Affordable (μ : Projected T → ℝ) (i : Fin 2) (g : Word 2 s → ℝ) : Prop :=
  ∀ (N : ℕ) (x : W 4), (∀ k < N, 0 < μ (piece i T x k)) →
    ∀ l < edge i T x N - (s-1), g (win s (stream i x) l) ≤
      ∑ k ∈ range N, charge μ i x l (l+s) k

theorem sample_cost (hs : 0 < s) {g : Word 2 s → ℝ} (hg : Affordable (imageLaw P i T) i g)
    (z : Word 4 (N*T)) (hz : 0 < table P.val (N*T) z) :
    ∑ w, occ (delete i z) w * g w ≤ (T + s - 1 : ℝ) *
      ∑ k ∈ range N, -log (imageLaw P i T (delete i (block T k z))) := by
  let x := pad z
  have hpos (k : ℕ) (hk : k < N) : 0 < imageLaw P i T (piece i T x k) :=
    (block_pos P hk z hz).trans_le (le_push (delete i) (nonneg P.val) (block T k z))
  have eq (w : Word 2 s) : occ (delete i z) w =
      tally (cyl w) (stream i x) (edge i T x N - (s-1)) := by
    simpa only [finiteCount, x, pad_pref, edge] using finiteCount_eq i (N*T) w (pad z)
  simp_rw [eq]
  rw [tally_cost]
  refine (sum_le_sum fun l hl ↦ hg N x hpos l (mem_range.mp hl)).trans ?_
  rw [sum_comm, mul_sum]
  exact sum_le_sum fun k _ ↦ charge_sum i hs (image_nonneg P i) (image_total P i T) x k _

theorem pool_finite (hs : 0 < s) {g : Word 2 s → ℝ} (hg : Affordable (imageLaw P i T) i g)
    (N : ℕ) : ∑ w, expected P.val i (N*T) w * g w ≤
      (T + s - 1 : ℝ) * (N * H (imageLaw P i T)) := by
  simp_rw [expected_sum, sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum]
  have he : H (imageLaw P i T) =
      ∑ v, table P.val T v * -log (imageLaw P i T (delete i v)) := by
    rw [← sum_push (delete i) (table P.val T) (fun a ↦ -log (imageLaw P i T a))]
    simp only [H_eq, imageLaw, mul_neg, sum_neg_distrib]
  rw [he, ← across_blocks P N T (fun v ↦ -log (imageLaw P i T (delete i v))), mul_sum]
  refine sum_le_sum fun z _ ↦ ?_
  rw [mul_left_comm]
  rcases (nonneg P.val z).eq_or_lt with e | e
  · simp [table] at e ⊢
    simp [← e]
  exact mul_le_mul_of_nonneg_left (sample_cost P i hs hg z e) e.le

theorem multiples (hT : 0 < T) : Tendsto (fun n : ℕ ↦ n*T) atTop atTop :=
  tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_right n hT) tendsto_id

theorem pool (hT : 0 < T) (hs : 0 < s) {g : Word 2 s → ℝ}
    (hg : Affordable (imageLaw P i T) i g) :
    T / 2 * (∑ w, table (Q P i) s w * g w) ≤ (T + s - 1 : ℝ) * H (imageLaw P i T) := by
  have ht : Tendsto (fun N : ℕ ↦ (T : ℝ) / 2 *
      ∑ w, 2 / ((N*T : ℕ) : ℝ) * expected P.val i (N*T) w * g w)
      atTop (𝓝 ((T : ℝ) / 2 * ∑ w, table (Q P i) s w * g w)) :=
    tendsto_const_nhds.mul (tendsto_finsetSum _ fun w _ ↦
      (((uniform_prob_Q i w).tendsto_at P).comp (multiples hT)).mul tendsto_const_nhds)
  apply le_of_tendsto ht
  filter_upwards [eventually_gt_atTop 0] with N hN
  simp only [mul_assoc, ← mul_sum]
  calc
    _ ≤ T / 2 * (2 / ((N*T : ℕ) : ℝ) * ((T + s - 1 : ℝ) * (N * H (imageLaw P i T)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pool_finite P i hs hg N)
        (by positivity)) (by positivity)
    _ = _ := by rw [Nat.cast_mul]; field_simp

end Growth1324.Forest.ProjectedEntropy
