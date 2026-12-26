module

public import Growth1324.Lower.Finite.Jumps.ShiftedJump
public import Growth1324.Lower.Finite.Jumps.ProfileDomination

/-! # Ordinary extension of a marked block

For a nonempty block sum over the empty marker and all nonempty
prefixes ending at a gap `i` with `width p i = i`. The terms with a final ordinary step recover the
earlier marked block followed by that step. All remaining terms
are nonnegative for a nonnegative test.
-/
@[expose] public section
namespace Domino.Checker.Direct.Cuts.Jump
open Finset
noncomputable section

variable {p q : Code} {g : ℕ} {r : ℝ} {t : Index}

def cuts (p : Code) := (range (p.length+1)).filter (fun i ↦ width p i = i)

def raw (p : Code) (F : Code → ℝ) := ∑ i ∈ cuts p, F (p.take i)

theorem action_eq (hr : SmallRoot g r) (p : Code) (F : Code → ℝ) :
    act (rate g) (den g r) p F =
    ∑ i ∈ cuts p, run (rate g) (den g r) (suffix p (max 1 i)) * F (p.take i) := by
  rw [act,← List.sum_toFinset _ (List.nodup_range.filter _)]
  have e : ((List.range (p.length+1)).filter (fun j ↦ width p j == j)).toFinset = cuts p := by
    ext i
    simp [cuts]
  rw [e]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [stable hr (normal_part ..) (by rw [length_part]; omega)]
  rfl

theorem earlier (h : t ∈ jumps p) (k : 1 ≤ fromGap t) :
    (cuts p).filter (fun i ↦ max 1 i ≤ fromGap t) = cuts (before p t) := by
  have lt := (from_lt h).trans_le (bounds h).2.1
  ext i
  simp only [cuts,mem_filter,mem_range,before,List.length_take]
  by_cases e : i ≤ fromGap t
  · have w : width (p.take (fromGap t)) i = width p i := by
      cases i with
      | zero => rfl
      | succ i => simp [width,List.getElem?_take_of_lt (show i < fromGap t from e)]
    rw [w]
    omega
  omega

private theorem exchange (p : Code) (F : Index → ℕ → ℝ) :
    (∑ i ∈ cuts p, ∑ t ∈ behind p (max 1 i), F t i) =
    ∑ t ∈ behind p 1, ∑ i ∈ cuts (before p t), F t i := by
  have e (i : ℕ) :
      behind p (max 1 i) = (behind p 1).filter (fun t ↦ max 1 i ≤ fromGap t) := by
    ext t
    rw [behind,mem_filter,mem_filter,behind,mem_filter]
    exact ⟨fun h ↦ ⟨⟨h.1,(max_le_iff.mp h.2).1⟩,h.2⟩,fun h ↦ ⟨h.1.1,h.2⟩⟩
  simp_rw [e,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun t ht ↦ ?_
  rw [← sum_filter,earlier (mem_filter.mp ht).1 (mem_filter.mp ht).2]

theorem extend (hr : SmallRoot g r) (p : Code) (F : Code → ℝ) :
    act (rate g) (den g r) p F = raw p F +
      ∑ t ∈ behind p 1, single (rate g) (den g r) p t *
        act (rate g) (den g r) (before p t) F := by
  rw [action_eq hr]
  simp only [suffix_run hr p,add_mul,one_mul,sum_mul,sum_add_distrib]
  rw [exchange p (fun t i ↦ single (rate g) (den g r) p t *
    run (rate g) (den g r) (suffix (before p t) (max 1 i)) * F (p.take i))]
  congr 1
  refine sum_congr rfl fun t _ ↦ ?_
  rw [action_eq hr,mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  have h := mem_range.mp (mem_filter.mp hi).1
  rw [before,List.length_take] at h
  rw [mul_assoc,show (before p t).take i = p.take i by
    rw [before,List.take_take,min_eq_left (by omega)]]

theorem single_nn (hr : SmallRoot g r) (p : Code) (t : Index) :
    0 ≤ single (rate g) (den g r) p t :=
  div_nonneg (Wider.retain_nn ..) (positive hr).2.le

theorem interaction_flip (z d : ℝ) (p q : Code) :
    interaction z d p q = interaction z d q p := by
  rw [interaction,interaction,retained_flip z p q,mul_comm]

theorem paired_flip (hr : SmallRoot g r) (p q : Code) :
    paired (rate g) (den g r) p q = paired (rate g) (den g r) q p := by
  simp only [paired,action_eq hr,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [mul_left_comm,interaction_flip]

theorem inherit_right (hr : SmallRoot g r) (p q : Code) :
    (∑ t ∈ behind q 1, single (rate g) (den g r) q t *
      paired (rate g) (den g r) p (before q t)) ≤ paired (rate g) (den g r) p q := by
  conv_rhs =>
    rw [paired,extend hr]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ ↦ Wider.act_nn hr _
    (fun _ ↦ Wider.interaction_nn hr _ _))

theorem inherit_left (hr : SmallRoot g r) (p q : Code) :
    (∑ t ∈ behind p 1, single (rate g) (den g r) p t *
      paired (rate g) (den g r) (before p t) q) ≤ paired (rate g) (den g r) p q := by
  rw [paired_flip hr p q]
  refine le_trans ?_ (inherit_right hr q p)
  exact (sum_congr rfl fun t _ ↦ congrArg (_ * ·) (paired_flip hr (before p t) q)).le

end
end Domino.Checker.Direct.Cuts.Jump
