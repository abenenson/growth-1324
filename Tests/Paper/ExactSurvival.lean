import Tests.Paper.ReaderEstimate
import Tests.Paper.Survival

/-! # Section 1.2, (2), for the exact rule of survival

Section 3.1 has two meanings of survival. In the first one the reader fails if it closes a bracket
that some vertex keeps frozen. In the second one only the record in {0,…,7} is known. The formula
(2) holds for both. The theorem `eq_sandwich` is for the record, and `eq_sandwich_exact` is for the
exact rule. -/

namespace PaperUpper
open RootCut Tests.Paper.ReaderEstimate
noncomputable section

/-- The history `es` survives under the exact rule. `Floor.TrueRun [n] es z` says that no token
closes a frozen bracket if n open brackets are supplied at the start. The supply on the page is
unlimited. A history has only finitely many closing brackets, and a larger supply does no harm, so
it survives with the unlimited supply if and only if it survives with some finite supply n. -/
def SurvivesExactly (es : Placement.History) : Prop := ∃ n z, Floor.TrueRun [n] es z

open scoped Classical in
/-- The probability of the history if it survives under the exact rule, and 0 otherwise. The reader
starts in the state ∅. -/
def exactTerm {F : StanleyWilf.Forest} (es : Partition.Run F) : ℝ :=
  (Scan.probability pkt.e b α es.val (pkt.e Contour.start) : ℝ) *
    if SurvivesExactly es.val then 1 else 0

/-- The probability that the reader survives F under the exact rule. The sum is over the histories
for F, which are the texts for all gaps of F. -/
def exactSurvival (F : StanleyWilf.Forest) : ℝ := ∑' es : Partition.Run F, exactTerm es

private theorem probability_nonneg (es : Placement.History) :
    (0 : ℝ) ≤ (Scan.probability pkt.e b α es (pkt.e Contour.start) : ℝ) :=
  Rat.cast_nonneg.mpr (Invariant.positive pkt.e b α_pos.le α_lt_one.le _ _)

private theorem exactTerm_eq {F : StanleyWilf.Forest} {es : Partition.Run F}
    (h : SurvivesExactly es.val) :
    exactTerm es = (Scan.probability pkt.e b α es.val (pkt.e Contour.start) : ℝ) := by
  rw [exactTerm,ite_eq_left h,mul_one]

private theorem exactTerm_zero {F : StanleyWilf.Forest} {es : Partition.Run F}
    (h : ¬ SurvivesExactly es.val) : exactTerm es = 0 := by
  rw [exactTerm,ite_eq_right h,mul_zero]

private theorem exactTerm_nonneg {F : StanleyWilf.Forest} (es : Partition.Run F) :
    0 ≤ exactTerm es := by
  by_cases h : SurvivesExactly es.val
  · rw [exactTerm_eq h]
    exact probability_nonneg _
  · exact (exactTerm_zero h).ge

/-- A run that survives under the exact rule also survives in the record. -/
private theorem exactTerm_le {F : StanleyWilf.Forest} (es : Partition.Run F) :
    exactTerm es ≤ (Bridge.execute pkt.e b α es.val [7] (pkt.e Contour.start) : ℝ) := by
  by_cases h : SurvivesExactly es.val
  · obtain ⟨_,_,run⟩ := id h
    obtain ⟨_,allowed⟩ := Floor.relax run
    rw [exactTerm_eq h,Bridge.trace pkt.e b α allowed]
  · rw [exactTerm_zero h,← Payment.unit]
    have p := probability_nonneg es.val
    unfold Payment.pay
    cases Payment.move es.val [7] <;> simp [p]

private theorem exact_le_record (F : StanleyWilf.Forest) :
    Summable (fun es : Partition.Run F ↦ exactTerm es) ∧
      exactSurvival F ≤ ReturnLaw.survive pkt.e b α F 7 (pkt.e Contour.start) := by
  have record := ReturnLaw.stackMass pkt.e b α_pos α_lt_one.le F 7 [] (pkt.e Contour.start)
  have sm := Summable.of_nonneg_of_le exactTerm_nonneg exactTerm_le record.summable
  exact ⟨sm,(sm.tsum_le_tsum exactTerm_le record.summable).trans record.tsum_eq.le⟩

/-- The histories of the interleavings are different, and all of them survive under the exact
rule. -/
private theorem interleavings_le (f : StanleyWilf.Forest) :
    Summable (fun z : Bounds.Inputs f ↦
      (Scan.probability pkt.e b α (SourceOrder.run z.val) (pkt.e Contour.start) : ℝ)) ∧
    ∑' z : Bounds.Inputs f,
      (Scan.probability pkt.e b α (SourceOrder.run z.val) (pkt.e Contour.start) : ℝ) ≤
        exactSurvival f.mirror := by
  have sm := (Bounds.sources pkt.e b α_pos α_lt_one.le f (pkt.e Contour.start) 7 (.inr rfl)).1
  refine ⟨sm,hasSum_le_inj _ (Bounds.embed f).injective (fun es _ ↦ exactTerm_nonneg es)
    (fun z ↦ ?_) sm.hasSum (exact_le_record f.mirror).1.hasSum⟩
  have h : SurvivesExactly (Bounds.embed f z).val := ⟨0,_,(SourceOrder.survive z.val).1⟩
  exact (exactTerm_eq h).ge

/-- (2) for the exact rule: under (U1), (U2) and (U3), for every plane forest F, the number
α^|F| (1 + (T_x f)(F)) is at most the probability that the reader survives F under the exact rule,
and this probability is at most V(F). The sum (T_x f)(F) and the sum for the probability
converge. -/
theorem eq_sandwich_exact (h₁ : U1) (h₂ : U2) (h₃ : U3) (F : StanleyWilf.Forest) :
    Summable (summand α x H F) ∧ Summable (fun es : Partition.Run F ↦ exactTerm es) ∧
      (α : ℝ)^vertices F * (1 + ∑' G : Output, summand α x H F G) ≤ exactSurvival F ∧
      exactSurvival F ≤ V H F := by
  obtain ⟨sm,_⟩ := mass_le h₁ h₂ F
  obtain ⟨s,e⟩ := collected sm
  obtain ⟨converges,record⟩ := exact_le_record F
  have lower := Charge.fromTests pkt.e b α_pos α_lt_one.le (brackets h₁ h₂) (prices h₁)
    (price_empty h₁) F.mirror
  have texts := interleavings_le F.mirror
  rw [StanleyWilf.Forest.mirror_mirror] at texts
  exact ⟨s,converges,e.trans_le ((sm.tsum_le_tsum lower texts.1).trans texts.2),
    record.trans (lemma10 h₁ h₃ F 7 _)⟩

/-- info: 'PaperUpper.eq_sandwich_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_sandwich_exact

end
end PaperUpper
