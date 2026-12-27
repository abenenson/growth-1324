import Growth1324.Lower.Analytic.Labels.Equations.LinearSystem
import Tests.Paper.RootCounts

/-! # The rules for the labels when a last tree is appended

Appendix E.1, (55) and (56).

The pair 𝐗⁼_G, 𝐗^≥_G stands for 𝟏⁼_G, 𝟏^≥_G or for N⁼_{G,i}, N^≥_{G,i} with a fixed i. The forest T'•H is `T'.join
(.node H .nil)`, and the label G = •H' G' is `.node H' G'`. -/

namespace PaperLower
open Domino Domino.Motif Domino.Checker.Direct.Cuts Finset
noncomputable section

/-- 𝟏⁼_G(T), which is 1 if T* = G. -/
def oneEq (G T : Forest) : ℝ := ind (T.mirror = G)

/-- 𝟏^≥_G(T), which is 1 if T* becomes G after some promotions, possibly none. -/
def oneGe (G T : Forest) : ℝ := ind (Promotes T.mirror G)

/-- 𝐗⁼_G. Here `none` stands for 𝟏⁼_G and `some i` for N⁼_{G,i}. -/
def Xeq : Option ℕ → Forest → Forest → ℝ
  | none, G => oneEq G
  | some i, G => Neq G i

/-- 𝐗^≥_G. Here `none` stands for 𝟏^≥_G and `some i` for N^≥_{G,i}. -/
def Xge : Option ℕ → Forest → Forest → ℝ
  | none, G => oneGe G
  | some i, G => Nge G i

/-- The pairs (G₁,G₂) with G = G₁G₂ and G₁ ≠ ∅. -/
def cuts (G : Forest) : Finset (Forest × Forest) := (Eight.splits G).toFinset.filter fun p ↦ p.1 ≠ .nil

theorem mem_cuts {G G₁ G₂ : Forest} : (G₁,G₂) ∈ cuts G ↔ G = G₁.join G₂ ∧ G₁ ≠ .nil := by
  rw [cuts,mem_filter,List.mem_toFinset,Eight.split_iff]
  exact and_congr_left fun _ ↦ eq_comm

/-! ### The functions of the library -/

theorem oneEq_eq (G T : Forest) : oneEq G T = Eight.uEvent false G T := by
  change ind (T.mirror = G) = if G = T.mirror then 1 else 0
  by_cases e : G = T.mirror
  · rw [ite_eq_left e]
    exact ind_true e.symm
  · rw [ite_eq_right e]
    exact ind_false fun h ↦ e h.symm

theorem oneGe_eq {G : Forest} (hG : G ≠ .nil) (T : Forest) : oneGe G T = Eight.uEvent true G T :=
  (censored_eq hG T.mirror).symm

theorem Xeq_eq (k : Option ℕ) (G T : Forest) : Xeq k G T = Eight.labelObs k false G T := by
  cases k with
  | none => exact oneEq_eq G T
  | some i => exact Neq_eq G i T

theorem Xge_eq (k : Option ℕ) {G : Forest} (hG : G ≠ .nil) (T : Forest) :
    Xge k G T = Eight.labelObs k true G T := by
  cases k with
  | none => exact oneGe_eq hG T
  | some i => exact Nge_eq hG i T

/-- The library also has the cut with G₁ = ∅, and its term is 0 there. -/
theorem empty_cut (H : Forest) : Eight.uEvent true .nil H = 0 := Eight.censor_nil H.mirror

/-! ### The two rules -/

/-- (55), (eq:exact): 𝐗⁼_G(T'•H) = 𝐗⁼_{G'}(T') 𝟏⁼_{H'}(H) for G = •H' G'. -/
theorem eq_exact (k : Option ℕ) (H' G' T' H : Forest) :
    Xeq k (.node H' G') (T'.join (.node H .nil)) = Xeq k G' T' * oneEq H' H := by
  rw [Xeq_eq,Xeq_eq,oneEq_eq]
  exact Eight.label_last k G' H' T' H

/-- (56), (eq:promoted): for G ≠ ∅,
𝐗^≥_G(T'•H) = 𝐗⁼_G(T'•H) + 𝐗^≥_G(T') + Σ 𝐗⁼_{G₂}(T') 𝟏^≥_{G₁}(H), where the sum is over G = G₁G₂ with G₁ ≠ ∅. -/
theorem eq_promoted (k : Option ℕ) {G : Forest} (hG : G ≠ .nil) (T' H : Forest) :
    Xge k G (T'.join (.node H .nil)) =
      Xeq k G (T'.join (.node H .nil)) + Xge k G T' + ∑ p ∈ cuts G, Xeq k p.2 T' * oneGe p.1 H := by
  have whole : ∑ p ∈ cuts G, Xeq k p.2 T' * oneGe p.1 H =
      ∑ p ∈ (Eight.splits G).toFinset, Eight.labelObs k false p.2 T' * Eight.uEvent true p.1 H := by
    rw [cuts,sum_filter]
    refine sum_congr rfl fun p _ ↦ ?_
    split_ifs with e
    · rw [Xeq_eq,oneGe_eq e]
    · rw [not_not.mp e,empty_cut,mul_zero]
  rw [whole,Xge_eq k hG,Xge_eq k hG,Xeq_eq]
  exact Eight.label_promoted k hG T' H

/-- info: 'PaperLower.eq_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_exact
/-- info: 'PaperLower.eq_promoted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_promoted

end
end PaperLower
