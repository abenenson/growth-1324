import Growth1324.Upper.Layers.LayerCodes

open StanleyWilf Filter Topology
open scoped Classical
noncomputable section
namespace Walk

def ratio (D : Input) := x D.α D.y / D.α
def constant (D : Input) := (1 - ratio D)⁻¹

theorem room (D : Input) (hr : ratio D < 1) :
    0 < constant D ∧ 1 + ratio D * constant D = constant D := by
  have h := sub_pos.mpr hr
  refine ⟨inv_pos.mpr h,?_⟩
  have e : (1 - ratio D) * constant D = 1 := mul_inv_cancel₀ h.ne'
  rw [sub_mul,one_mul] at e
  exact (sub_eq_iff_eq_add.mp e).symm

theorem words_le (D : Input) (hr : ratio D < 1) (N m : ℕ) :
    (∑ w ∈ words N m, x D.α D.y ^ weight lengthOf w) ≤ constant D := by
  have hc := room D hr
  have hn : 0 ≤ ratio D := div_nonneg (x_nonneg D) (Rat.cast_pos.mpr D.ha).le
  induction m with
  | zero =>
    simp only [words,Finset.sum_singleton,weight,List.map_nil,List.sum_nil,pow_zero]
    exact (le_add_of_nonneg_right (mul_nonneg hn hc.1.le)).trans_eq hc.2
  | succ m ih =>
    rw [words,branch_sum,← Finset.sum_mul]
    refine le_trans ?_ hc.2.le
    exact add_le_add le_rfl (mul_le_mul (chain_bound D N N) ih
      (Finset.sum_nonneg fun _ _ => pow_nonneg (x_nonneg D) _) hn)

variable (E : LayerEncoding) (D : Input) (hr : ratio D < 1)

include E hr in
/-- A layer encoding and input with ratio below one bound the weighted count at every size by 1/(1−ratio). -/ theorem count_weighted (n : ℕ) :
    (StanleyWilf.count n : ℝ) * x D.α D.y ^ n ≤ constant D := by
  let _ : Fintype (Av n) := Fintype.ofFinite _
  have h := compare_sum (s := Finset.univ) (encode E) (encode_inj E n)
    (fun p _ => encoded_mem E p) (fun l => x D.α D.y ^ weight lengthOf l)
    (fun _ => pow_nonneg (x_nonneg D) _)
  simp_rw [encoded_size] at h
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card] at h
  exact h.trans (words_le D hr n n)

include E hr in
theorem majorant (hx : 0 < x D.α D.y) (n : ℕ) :
    (StanleyWilf.count n : ℝ) ≤ constant D * (x D.α D.y)⁻¹ ^ n := by
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (pow_pos hx _)]
  exact count_weighted E D hr n

include E hr in
/-- With a layer encoding, input of ratio below one and x > 0, the roots converge to a limit at most 1/x. -/ theorem growth (hx : 0 < x D.α D.y) :
    ∃ L : ℝ, Tendsto root atTop (𝓝 L) ∧ (∀ n : ℕ, 0 < n → root n ≤ L) ∧
      L ≤ (x D.α D.y)⁻¹ := by
  have h := majorant E D hr hx
  obtain ⟨L,lim,all,_⟩ := bound_of_majorant (room D hr).1 (inv_pos.mpr hx)
    (lt_add_one _) h
  refine ⟨L,lim,all,?_⟩
  by_contra! he
  obtain ⟨l,ll,_,hlt⟩ := bound_of_majorant (room D hr).1 (inv_pos.mpr hx) he h
  exact (ne_of_lt hlt) (tendsto_nhds_unique ll lim)

include E hr in
theorem target (hx : x D.α D.y = 1000 / 11999) :
    (∃ L : ℝ, Tendsto root atTop (𝓝 L) ∧ (∀ n : ℕ, 0 < n → root n ≤ L) ∧
      L ≤ 11999 / 1000) ∧ Bound 12 := by
  have pos : 0 < x D.α D.y := by rw [hx]; norm_num
  obtain ⟨L,lim,all,h⟩ := growth E D hr pos
  rw [hx,inv_div] at h
  exact ⟨⟨L,lim,all,h⟩,L,lim,all,h.trans_lt (by norm_num)⟩

end Walk
