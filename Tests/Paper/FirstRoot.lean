module

public import Tests.Paper.WordSums

@[expose] public section

/-! # The lower bound, the proposition on the first root of the Y -/

open Growth1324.Lower TreeGaps RoundedParents
open scoped ENNReal

namespace PaperLower
noncomputable section
variable {m : ℕ}

theorem sum_from_one (f : ℕ → ℝ≥0∞) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, f i = ∑ i ∈ Finset.range n, f (i + 1) := by
  have e : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by
    ext i
    simp only [Finset.mem_Icc,Finset.mem_Ico]
    omega
  rw [e,Finset.sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.add_comm]

/-- The proposition on the first root of the Y. Let 0 < p < 1, m ≥ 2 and h = 1-p. The columns `colR`, `colP`, `colV`
and `colZ` are the sums over continuations r, p, v and z, with values in [0,∞], `colRo` is r°, and Λ(v) is `Lam`. For
v ≥ 0 on the shapes with U(v) < 1:
(a) All values r(A,T)(S), v(T)(S), z(F)(S), and p(A,T)(S) for A ≠ ∅, are finite.
(b) p(A,T) = r(A,T) + r(A⁻,T) for A ≠ ∅. Here A = •(B)A' and A⁻ = BA'.
(c) r(A,T) = h (M_∅ p(A,T) + ∑_{i=1}^{t(A)-1} C(A_{≤i},i) p(A_{>i},T) + ∑_{j=0}^{t(T)} C(A T_{≤j},t(A)) v(T_{>j})) for
A ≠ ∅.
(d) z(F) = h⁻¹ r(A,T) + M_∅ v(F) + ∑_{i=1}^{t(F)} C(F_{≤i},1) v(F_{>i}) for F = •(A)T.
(e) v(∅)(S) = (M_∅ v(∅))(S) for S ≠ ∅.
(f) Λ(v) ≤ U(v), and r(A,T)(∅) = (1-Λ(v))⁻¹ ∑_J v(J) r°(A,T)(J) for A ≠ ∅, where J runs over the shapes.
(g) Γ_v(I) = h^t(I) z(I)(∅) for every shape I.
(h) For every shape I there is one expression, built from the variables v(J), nonnegative constants and 1/(1-Λ(v)) by
sums and products, whose value is Γ_v(I) for every v ≥ 0 with U(v) < 1. -/
theorem proposition_first (hm : 2 ≤ m) {p : ℝ} (hp : 0 < p) (hq : p < 1) :
    (∀ v : Shape m → ℝ, 0 ≤ v → U v < 1 →
      (∀ A T S, colR (1 - p) v A T S < ∞ ∧ colV (1 - p) v T S < ∞ ∧ colZ (1 - p) v T S < ∞ ∧
        (A ≠ [] → colP (1 - p) v A T S < ∞)) ∧
      (∀ B A T S, colP (1 - p) v (node B :: A) T S =
        colR (1 - p) v (node B :: A) T S + colR (1 - p) v (B ++ A) T S) ∧
      (∀ A T S, A ≠ [] → colR (1 - p) v A T S = ENNReal.ofReal (1 - p) *
        (opM v [] (colP (1 - p) v A T) S +
          ∑ i ∈ Finset.Ico 1 A.length, opC v (A.take i) i (colP (1 - p) v (A.drop i) T) S +
          ∑ j ∈ Finset.range (T.length + 1),
            opC v (A ++ T.take j) A.length (colV (1 - p) v (T.drop j)) S)) ∧
      (∀ F A T S, F = node A :: T → colZ (1 - p) v F S =
        ENNReal.ofReal (1 - p)⁻¹ * colR (1 - p) v A T S + opM v [] (colV (1 - p) v F) S +
          ∑ i ∈ Finset.Icc 1 F.length, opC v (F.take i) 1 (colV (1 - p) v (F.drop i)) S) ∧
      (∀ S, S ≠ [] → colV (1 - p) v [] S = opM v [] (colV (1 - p) v []) S) ∧
      Lam (1 - p) v ≤ U v ∧
      (∀ A T, A ≠ [] → colR (1 - p) v A T [] = ENNReal.ofReal (1 - Lam (1 - p) v)⁻¹ *
        ∑ J : Shape m, ENNReal.ofReal (v J) * colRo (1 - p) v A T J.val) ∧
      ∀ I : Shape m, Gamma p v I = ENNReal.ofReal ((1 - p) ^ I.val.length) * colZ (1 - p) v I.val []) ∧
    ∀ I : Shape m, ∃ e : Expression m, ∀ v : Shape m → ℝ, 0 ≤ v → U v < 1 →
      0 ≤ e.eval (1 - p) v ∧ Gamma p v I = ENNReal.ofReal (e.eval (1 - p) v) := by
  have price : MaskedJoins.PriceOK (1 - p) := ⟨by linarith,by linarith⟩
  have hh : 0 < 1 - p := price.1
  have : Finite (BlockRenewal.Index (lib hm)) := index_finite hm ∅
  have inside {v : Shape m → ℝ} (hv : 0 ≤ v) (hu : U v < 1) : MaskedJoins.Inside (pull hm ∅ v) :=
    ⟨pull_nonneg hm ∅ hv,(u_eq hm ∅ v).symm.trans_lt hu⟩
  constructor
  · intro v hv hu
    have first := (rd hm).firstCut price (inside hv hu)
    have rr (A T : Forest) : colR (1 - p) v A T = (rd hm).R (pull hm ∅ v) (1 - p) A T :=
      funext (colR_eq hm hh hv A T)
    have vv (T : Forest) : colV (1 - p) v T = (rd hm).V (pull hm ∅ v) (1 - p) T :=
      funext (colV_eq hm hh hv T)
    have zz (T : Forest) : colZ (1 - p) v T = (rd hm).z (pull hm ∅ v) (1 - p) T :=
      funext (colZ_eq hm hh hv T)
    have pp (A T : Forest) (ne : A ≠ []) :
        colP (1 - p) v A T = (rd hm).P (pull hm ∅ v) (1 - p) A T := by
      cases A with
      | nil => exact (ne rfl).elim
      | cons a A => exact funext (colP_eq hm hh hv a A T)
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro A T S
      have b := first.bounded A T S
      refine ⟨?_,?_,?_,fun ne ↦ ?_⟩
      · rw [rr]
        exact lt_top_iff_ne_top.mpr b.1
      · rw [vv]
        exact lt_top_iff_ne_top.mpr (first.bounded [] T S).1
      · rw [zz]
        exact lt_top_iff_ne_top.mpr b.2.2
      · rw [pp A T ne]
        exact lt_top_iff_ne_top.mpr b.2.1
    · intro B A T S
      have b := congrFun (first.promoteRoot (node B) A T) S
      have e : MaskedJoins.promote (node B :: A) = B ++ A := MaskedJoins.promote_node B A
      rw [e] at b
      rw [pp _ T (List.cons_ne_nil _ _),rr,rr]
      exact b
    · intro A T S ne
      cases A with
      | nil => exact (ne rfl).elim
      | cons a A =>
        have b := first.active a A T S
        rw [← first.promoteRoot] at b
        rw [rr,b,← opM_eq hm,pp _ T ne,add_assoc]
        congr 2
        have split := Fin.sum_univ_eq_sum_range
          (fun i ↦ (rd hm).term (pull hm ∅ v) (1 - p) (a :: A) T (i + 1) S) (a :: A ++ T).length
        have total : (a :: A ++ T).length = A.length + (T.length + 1) := by
          rw [List.length_append,List.length_cons]
          omega
        change ∑ i : Fin (a :: A ++ T).length, (rd hm).term (pull hm ∅ v) (1 - p) (a :: A) T
          (i.val + 1) S = _
        rw [split,total,Finset.sum_range_add,Finset.sum_Ico_eq_sum_range]
        refine congrArg₂ (· + ·) ?_ ?_
        · refine Finset.sum_congr (congrArg Finset.range (by rw [List.length_cons]; omega)) ?_
          intro i hi
          have lt : i + 1 < (a :: A).length := Nat.succ_lt_succ (Finset.mem_range.mp hi)
          have len : ((a :: A).take (i + 1)).length = i + 1 := by
            rw [List.length_take]
            omega
          have some : (a :: A).drop (i + 1) ≠ [] := by
            intro e
            have l := congrArg List.length e
            rw [List.length_drop,List.length_nil] at l
            omega
          rw [first.before (a :: A) T (i + 1) lt,len,opC_eq,Nat.add_comm 1 i,pp _ T some]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          have e : A.length + j + 1 = (a :: A).length + j := by
            rw [List.length_cons]
            omega
          rw [e,first.after (a :: A) T ne j,opC_eq,vv]
    · rintro F A T S rfl
      have b := first.initial A T S
      change (rd hm).z (pull hm ∅ v) (1 - p) (node A :: T) S = ENNReal.ofReal (1 - p)⁻¹ *
        (rd hm).R (pull hm ∅ v) (1 - p) A T S +
          (MaskedJoins.act ((rd hm).transition (pull hm ∅ v) [])
            ((rd hm).V (pull hm ∅ v) (1 - p) (node A :: T)) S +
            ∑ i : Fin ([] ++ (node A :: T)).length,
              (rd hm).term (pull hm ∅ v) (1 - p) [] (node A :: T) (i.val + 1) S) at b
      rw [zz,b,rr,← opM_eq hm,vv,add_assoc]
      congr 2
      rw [sum_from_one,← Fin.sum_univ_eq_sum_range (fun i ↦ opC v ((node A :: T).take (i + 1)) 1
        (colV (1 - p) v ((node A :: T).drop (i + 1))) S)]
      change ∑ i : Fin (node A :: T).length, _ = _
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [first.ordinary (node A :: T) i,opC_eq,vv]
    · intro S ne
      rw [vv,first.finish S ne,opM_eq]
    · rw [← lam_eq hm,u_eq hm ∅]
      exact (MaskedJoins.discount_bounds hh.le price.2 (pull_nonneg hm ∅ hv)).2
    · intro A T ne
      cases A with
      | nil => exact (ne rfl).elim
      | cons a A =>
        have b := first.eliminate (a :: A) T
        rw [ite_eq_right ne,lam_eq,← (shapeEquiv hm ∅).tsum_eq,tsum_fintype] at b
        rw [rr,(rd hm).r_active,b]
        refine congrArg (ENNReal.ofReal (1 - Lam (1 - p) v)⁻¹ * ·)
          (Finset.sum_congr rfl fun J _ ↦ ?_)
        rw [colRo_eq hm hh price.2 hv hu]
        exact congrArg (fun F : Forest ↦ BlockRenewal.nn (pull hm ∅ v) (shapeEquiv hm ∅ J) *
          MaskedJoins.total (pull hm ∅ v) ((rd hm).peel (1 - p) (a :: A) T F)) (forest_id hm ∅ J.val)
    · intro I
      have b := (rd hm).record (pull hm ∅ v) hq (shapeEquiv hm ∅ I)
      rw [gamma_eq hm ∅ hq.le hv,zz]
      exact b.trans (congrArg (fun F : Forest ↦ ENNReal.ofReal ((1 - p) ^ I.val.length) *
        (rd hm).z (pull hm ∅ v) (1 - p) F []) (forest_id hm ∅ I.val))
  · intro I
    obtain ⟨e,he⟩ := (rd hm).exact_formula price (shapeEquiv hm ∅ I)
    refine ⟨translate hm e,fun v hv hu ↦ ?_⟩
    rw [translate_eval,gamma_eq hm ∅ hq.le hv]
    exact ⟨e.nn price (inside hv hu),he _ (inside hv hu)⟩

end
end PaperLower

/-- info: 'PaperLower.proposition_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperLower.proposition_first
