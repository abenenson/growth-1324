import Tests.Paper.BlockMeasure
import Tests.Paper.GapDeletion
import Growth1324.Lower.Finite.Copies.Scaled.ProvedStep

/-! # Prices for all blocks, Section 4.3, Lemma 16 and Lemma 17

Lemma 16 compares the number 𝓘 of a forest with that of the forest after the deletion of one inner
gap. Lemma 17 extends the inequality of (L2) from the representatives to all blocks. The number 𝓘,
the measure ν, the deletion and the factor χ_k are those of the page. -/
namespace PaperLower
open Domino Domino.Motif Domino.Motif.Bind
open Domino.Checker.Direct Domino.Checker.Direct.Cuts
open Finset
noncomputable section

attribute [local irreducible] Domino.Motif.Bind.Ticks.Real.ps Domino.Motif.Bind.Ticks.Full.sheet

private theorem whole_part (F : Forest) :
    part (Context.code F) 0 (nodes F) = Context.code F := by
  have e : part (Context.code F) 0 (Context.code F).length = clip (Context.code F) 1 := by
    simp [part]
  rw [← Context.code_length F,e]
  exact (Context.code_whole F).1

/-- **Lemma 16**, Section 4.3: 𝓘(𝔟,𝔟') ≥ χ_k 𝓘(𝔠,𝔟') if the forest 𝔠 arises from the forest 𝔟 by
deletion of the inner gap k. Here 𝔟' = (a,b] is any closed block of any forest F'. It is empty for
a = b, and it is the whole forest F' for a = 0 and b = |F'|. -/
theorem lemma16 {𝔟 𝔠 : Forest} {k : ℕ} (h : DeletesGap k 𝔟 𝔠) (F' : Forest) {a b : ℕ}
    (closed : Closed F' ⟨a,b⟩) :
    gapFactor 𝔟 k * 𝓘 𝔠 0 (nodes 𝔠) F' a b ≤ 𝓘 𝔟 0 (nodes 𝔟) F' a b := by
  obtain ⟨pos,hk,e⟩ := deletesGap_iff.mp h
  have inner : k < (Context.code 𝔟).length := hk.trans_eq (Context.code_length 𝔟).symm
  have ab : a ≤ b := closed.1
  have hb : b ≤ nodes F' := closed.2.1
  have label : Context.code (between F' ⟨a,b⟩) = part (Context.code F') a b :=
    interval_label F' closed
  have whole : Whole (part (Context.code F') a b) := by
    rw [← label]
    exact Context.code_whole _
  have s := Copy.stepGain root_ok (Copy.erase_deletes pos inner)
    (Copy.erase_whole (Context.code_whole 𝔟) pos inner) (Context.code_whole 𝔟) whole
  rw [gain_eq 𝔟 hk,← e,rate_z,den_value] at s
  rw [𝓘_eq 𝔠 F' le_rfl (Nat.zero_le _) hb ab,𝓘_eq 𝔟 F' le_rfl (Nat.zero_le _) hb ab,
    whole_part,whole_part]
  exact s

/-- **Lemma 17**, Section 4.3: ∑_{𝔞,𝔞'} ν_𝔟(𝔞) ν_𝔟'(𝔞') e^{p_𝔞·p_𝔞'} ≤ 𝓘(𝔟,𝔟') under (L2), for all
blocks 𝔟 = (a,b] of F and 𝔟' = (a',b'] of F'. A block may be empty, and it need not be closed. -/
theorem lemma17 (h₂ : L2) (F F' : Forest) {a b a' b' : ℕ} (hb : b ≤ nodes F) (ab : a ≤ b)
    (hb' : b' ≤ nodes F') (ab' : a' ≤ b') :
    ∑ 𝔞, ∑ 𝔞', ν F a b 𝔞 * ν F' a' b' 𝔞' * Real.exp (px 𝔞 * px 𝔞' + py 𝔞 * py 𝔞') ≤
      𝓘 F a b F' a' b' := by
  have pay := Jump.Prices.pays root_ok (prices_checked h₂)
    (LowerTop.assignment.rows (Cuts.rate Join.grid) (den Join.grid root8)
      (part (Context.code F) a b))
    (LowerTop.assignment.rows (Cuts.rate Join.grid) (den Join.grid root8)
      (part (Context.code F') a' b'))
  rw [rate_z,den_value] at pay
  rw [𝓘_eq F F' hb ab hb' ab']
  refine le_of_eq_of_le ?_ pay
  have first : ∀ 𝔞 : Rep,
      ∑ 𝔞', ν F a b 𝔞 * ν F' a' b' 𝔞' * Real.exp (px 𝔞 * px 𝔞' + py 𝔞 * py 𝔞') =
        ν F a b 𝔞 * ∑ 𝔞', ν F' a' b' 𝔞' * Real.exp (px 𝔞 * px 𝔞' + py 𝔞 * py 𝔞') := by
    intro 𝔞
    rw [mul_sum]
    exact sum_congr rfl fun 𝔞' _ ↦ mul_assoc _ _ _
  rw [sum_congr rfl fun 𝔞 _ ↦ first 𝔞,ν_sum F hb ab
    (fun 𝔞 ↦ ∑ 𝔞', ν F' a' b' 𝔞' * Real.exp (px 𝔞 * px 𝔞' + py 𝔞 * py 𝔞')),Jump.Prices.charge]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [ν_sum F' hb' ab' (fun 𝔞' ↦
    Real.exp (px (origin r) * px 𝔞' + py (origin r) * py 𝔞')),mul_sum]
  refine sum_congr rfl fun r' _ ↦ ?_
  rw [row_score,mul_assoc]

/-- info: 'PaperLower.lemma16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lemma16
/-- info: 'PaperLower.lemma17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lemma17

end
end PaperLower
