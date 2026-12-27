import Tests.Paper.BlockMeasure
import Growth1324.Lower.Finite.Units.Repetition

/-! # Sums over the words of marks

Section 4.3 and Section 4.5: the sum over the words of marks with the weight ref(ξ), for one forest and for a list of
forests, and its value in the library. -/

namespace PaperLower
open Domino Domino.Motif Domino.Checker.Direct Domino.Checker.Direct.Cuts
open Finset
noncomputable section

/-! The lists of the data stay closed, since their lengths would otherwise be computed. -/
attribute [local irreducible] Domino.Motif.Bind.Ticks.Real.ps Domino.Motif.Bind.Ticks.Full.sheet

/-! ### One forest -/

/-- The library gives a mass to each paid label and to the empty block. -/
def rowMass (p : Code) (j : Option PaidRow) : ℝ := Bind.LowerTop.assignment.table z g₀ p j

private theorem over_rows (p : Code) (H : Rep → ℝ) : ∑ r, rowMass p r * H (origin r) =
    ∑ 𝔞, (∑ r with origin r = 𝔞, rowMass p r) * H 𝔞 := by
  rw [← sum_fiberwise univ origin (fun r ↦ rowMass p r * H (origin r))]
  refine sum_congr rfl fun 𝔞 _ ↦ ?_
  rw [sum_mul]
  exact sum_congr rfl fun r hr ↦ by rw [(mem_filter.mp hr).2]

private theorem partition_words (F : Forest) (m : ℕ) (hm : m ≤ nodes F) (N : ℕ)
    (G : List Rep → ℝ) (hN : m ≤ N) :
    Jump.partition z g₀ N ((Context.code F).take m)
      (fun xs ↦ Jump.paint rowMass xs (fun u ↦ G (u.map origin))) =
        ∑ ξ ∈ words m, ref F m ξ * G (ξ.map Prod.snd) := by
  induction m using Nat.strong_induction_on generalizing N G with
  | ind m ih =>
    have len : ((Context.code F).take m).length = m := by
      rw [List.length_take,Context.code_length,min_eq_left hm]
    rw [sum_words,ref,Rj_eq F hm]
    cases N with
    | zero =>
      obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hN
      rw [range_zero,sum_empty,add_zero]
      rfl
    | succ N =>
      rw [Jump.partition,len]
      refine congrArg₂ (· + ·) rfl (sum_congr rfl fun i hi ↦ ?_)
      have lt := mem_range.mp hi
      rw [List.take_take,min_eq_left lt.le,
        Motif.Assignment.block _ (hm.trans_eq (Context.code_length F).symm)]
      let H (𝔞 : Rep) : ℝ := ∑ ξ ∈ words i, ref F i ξ * G (𝔞 :: ξ.map Prod.snd)
      have paint : Jump.partition z g₀ N ((Context.code F).take i) (fun w ↦
          Jump.paint rowMass (part (Context.code F) i m :: w) (fun u ↦ G (u.map origin))) =
            ∑ r, rowMass (part (Context.code F) i m) r * H (origin r) := by
        refine (Jump.partition_all z g₀ N ((Context.code F).take i)
          (rowMass (part (Context.code F) i m)) (fun r w ↦
            Jump.paint rowMass w (fun u ↦ G (origin r :: u.map origin)))).trans ?_
        exact sum_congr rfl fun r _ ↦ congrArg (rowMass (part (Context.code F) i m) r * ·)
          (ih i lt (lt.le.trans hm) N (fun w ↦ G (origin r :: w)) (by omega))
      rw [paint,over_rows]
      refine sum_congr rfl fun 𝔞 _ ↦ ?_
      have value : ν F i m 𝔞 = ∑ r with origin r = 𝔞, rowMass (part (Context.code F) i m) r :=
        ν_table F hm lt.le 𝔞
      rw [← value]
      change ν F i m 𝔞 * ∑ ξ ∈ words i, ref F i ξ * G (𝔞 :: ξ.map Prod.snd) = _
      rw [mul_sum]
      exact sum_congr rfl fun ξ _ ↦
        (mul_assoc (ν F i m 𝔞) (ref F i ξ) (G (𝔞 :: ξ.map Prod.snd))).symm

/-- The sum of ref(ξ) G(ξ) over all words ξ of F, where G depends on the representatives, is the sum of the library
over the marks of F. -/
theorem word_sum (F : Forest) (G : List Rep → ℝ) :
    ∑ ξ ∈ words (nodes F), ref F (nodes F) ξ * G (ξ.map Prod.snd) =
      Jump.tally rowMass z g₀ [F] (fun u ↦ G (u.map origin)) := by
  have full : (Context.code F).take (nodes F) = Context.code F :=
    List.take_of_length_le (Context.code_length F).le
  have s := partition_words F (nodes F) le_rfl (nodes F) G le_rfl
  rw [full] at s
  rw [← s,Jump.tally,Jump.parts]
  simp only [Jump.parts,List.append_nil]

/-! ### Several forests in a row -/

/-- One word for each forest of a list. -/
def listWords : List Forest → Finset (List (List Mark))
  | [] => {[]}
  | F :: L => (words (nodes F) ×ˢ listWords L).image (fun x ↦ x.1 :: x.2)

/-- The product of the weights ref(ξ), one for each forest of the list. -/
def listRef : List Forest → List (List Mark) → ℝ
  | F :: L, ξ :: Ξ => ref F (nodes F) ξ * listRef L Ξ
  | _, _ => 1

/-- The representatives of all marks in the order of the draws, from the last forest of the list to the first. -/
def listMarks (Ξ : List (List Mark)) : List Rep := Ξ.reverse.flatMap (List.map Prod.snd)

theorem listMarks_cons (ξ : List Mark) (Ξ : List (List Mark)) :
    listMarks (ξ :: Ξ) = listMarks Ξ ++ ξ.map Prod.snd := by
  simp only [listMarks,List.reverse_cons,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]

theorem listWords_sum (F : Forest) (L : List Forest) (f : List (List Mark) → ℝ) :
    ∑ Ξ ∈ listWords (F :: L), f Ξ = ∑ ξ ∈ words (nodes F), ∑ Ξ ∈ listWords L, f (ξ :: Ξ) := by
  rw [listWords,sum_image,sum_product]
  rintro ⟨ξ,Ξ⟩ _ ⟨ζ,Z⟩ _ e
  have e' : ξ :: Ξ = ζ :: Z := e
  cases e'
  rfl

private theorem tally_finset {κ : Type} (L : List Forest) (s : Finset κ) (c : κ → ℝ)
    (f : κ → List (Option PaidRow) → ℝ) :
    Jump.tally rowMass z g₀ L (fun w ↦ ∑ i ∈ s, c i * f i w) =
      ∑ i ∈ s, c i * Jump.tally rowMass z g₀ L (f i) := by
  have e := Jump.tally_all rowMass z g₀ L (fun i : ↥s ↦ c i) (fun i ↦ f i)
  rw [← sum_coe_sort s (fun i ↦ c i * Jump.tally rowMass z g₀ L (f i)),← e]
  exact congrArg _ (funext fun w ↦ (sum_coe_sort s (fun i ↦ c i * f i w)).symm)

/-- The same for a list of forests. The library reads the list from the last forest to the first. -/
theorem list_sum (L : List Forest) (G : List Rep → ℝ) :
    ∑ Ξ ∈ listWords L, listRef L Ξ * G (listMarks Ξ) =
      Jump.tally rowMass z g₀ L.reverse (fun u ↦ G (u.map origin)) := by
  induction L generalizing G with
  | nil =>
    rw [listWords,sum_singleton]
    exact one_mul _
  | cons F L ih =>
    have last (u : List (Option PaidRow)) :
        Jump.tally rowMass z g₀ [F] (fun v ↦ G ((u ++ v).map origin)) =
          ∑ ξ ∈ words (nodes F), ref F (nodes F) ξ * G (u.map origin ++ ξ.map Prod.snd) := by
      rw [word_sum F (fun w ↦ G (u.map origin ++ w))]
      simp only [List.map_append]
    rw [List.reverse_cons,Domino.Transport.Batch.tally_append,listWords_sum]
    simp only [last]
    rw [tally_finset]
    refine sum_congr rfl fun ξ _ ↦ ?_
    rw [← ih (fun w ↦ G (w ++ ξ.map Prod.snd)),mul_sum]
    refine sum_congr rfl fun Ξ _ ↦ ?_
    rw [listMarks_cons,listRef,mul_assoc]

/-- info: 'PaperLower.word_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms word_sum
/-- info: 'PaperLower.list_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms list_sum

end
end PaperLower
