module

public import Growth1324.Lower.MaskedJoins.Gates

@[expose] public section

namespace Growth1324.Lower.MaskedJoins
open BlockRenewal AlignedTransfer
noncomputable section
variable {B : Library} {t : Table B} {v w : Values B} {h p : ℝ}

theorem arg_lt (hh : PriceOK h) (hv : Inside v) (b : Bool) : arg h v b < 1 := by
  cases b
  · exact hv.2
  · exact (discount_bounds hh.1.le hh.2 hv.1).2.trans_lt hv.2

theorem arg_mono (hh : PriceOK h) (vw : v ≤ w) (b : Bool) : arg h v b ≤ arg h w b := by
  cases b <;> simp only [arg,Bool.false_eq_true,ite_false,ite_true,discount,U,tsum_fintype]
  · exact Finset.sum_le_sum fun j _ => vw _
  · exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (vw _) (pow_nonneg hh.1.le _)

theorem arg_cont (h : ℝ) (b : Bool) : Continuous (fun v : Values B => arg h v b) := by
  cases b <;> simp [arg,U,discount] <;> fun_prop

namespace Expr

theorem ordered (hh : PriceOK h) (nt : 0 ≤ t) (hv : Inside v) (hw : Inside w)
    (vw : v ≤ w) (e : Expr B) :
    0 ≤ value h t v e ∧ value h t v e ≤ value h t w e := by
  induction e with
  | input i => exact ⟨hv.1 i,vw i⟩
  | param a =>
    refine ⟨?_,le_rfl⟩
    cases a with
    | inl x => exact x.property
    | inr k => exact nt k
  | add _ _ a b => exact ⟨add_nonneg a.1 b.1,add_le_add a.2 b.2⟩
  | mul _ _ a b =>
    exact ⟨mul_nonneg a.1 b.1,mul_le_mul a.2 b.2 b.1 (a.1.trans a.2)⟩
  | geom b =>
    exact ⟨(inv_pos.mpr (sub_pos.mpr (arg_lt hh hv b))).le,
      inv_anti₀ (sub_pos.mpr (arg_lt hh hw b)) (sub_le_sub_left (arg_mono hh vw b) _)⟩

theorem continuous (hh : PriceOK h) {s : Set (Table B × Values B)}
    (hs : ∀ z ∈ s, Inside z.2) (e : Expr B) :
    ContinuousOn (fun z => value h z.1 z.2 e) s := by
  induction e with
  | input i => exact ((continuous_apply i).comp continuous_snd).continuousOn
  | param a =>
    cases a with
    | inl x => exact continuousOn_const
    | inr k => exact ((continuous_apply k).comp continuous_fst).continuousOn
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | geom b =>
    apply ContinuousOn.inv₀
    · exact (continuous_const.sub ((arg_cont h b).comp continuous_snd)).continuousOn
    · exact fun z hz => (sub_pos.mpr (arg_lt hh (hs z hz) b)).ne'

end Expr

namespace ReadingMap
variable [Finite (Index B)] (L : ReadingMap B) (hp : PriceOK (1-p))

theorem ordered (nt : 0 ≤ t) (hv : Inside v) (hw : Inside w) (vw : v ≤ w) :
    0 ≤ L.step hp t v ∧ L.step hp t v ≤ L.step hp t w := by
  have a (i : Index B) := Expr.ordered hp nt hv hw vw (L.output hp i)
  simp only [L.output_eq] at a
  exact ⟨fun i => (a i).1,fun i => (a i).2⟩

theorem continuous {s : Set (Table B × Values B)} (hs : ∀ z ∈ s, Inside z.2) :
    ContinuousOn (fun z => L.step hp z.1 z.2) s := by
  apply continuousOn_pi.mpr
  intro i
  simpa only [L.output_eq] using Expr.continuous hp hs (L.output hp i)

theorem singleton (nt : 0 ≤ t) (hv : Inside v) :
    t (ss B) / (1-U v) ≤ L.step hp t v (single B) := by
  have pos : Lowering (entry t) (entry t) := fun d a => ⟨entry_nn nt d a,le_rfl⟩
  have d : tensor (entry t) (single B).val (single B).val = t (ss B) := by
    change entry t B.single B.single * 1 = _
    rw [mul_one]
    exact entry_key t (ss B)
  rw [div_eq_mul_inv]
  refine (mul_le_mul_of_nonneg_left (L.lone_bound hp hv) (nt (ss B))).trans ?_
  rw [← d]
  exact (Summable.of_finite (L := .unconditional _)).le_tsum (single B) (fun i _ =>
    mul_nonneg (pos.product (single B).val i.val).1 ((L.admissible hp v hv.1 hv.2).1 i))

end ReadingMap
end
end Growth1324.Lower.MaskedJoins
