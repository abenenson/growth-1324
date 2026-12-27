import Tests.Paper.GapDeletion

/-! # The condition (L2) as printed, Sections 4.1 and 4.3

The printed condition speaks about representative forests, the number 𝓘 of two blocks, and deleted
gaps. The theorem `L2_iff` proves that it is equivalent to the condition `L2` on the stored codes. -/
namespace PaperLower
open Domino Domino.Motif Domino.Motif.Bind
open Domino.Checker.Direct Domino.Checker.Direct.Cuts
noncomputable section

attribute [local irreducible] Domino.Motif.Bind.Ticks.Real.ps Domino.Motif.Bind.Ticks.Full.sheet

/-- (L2), "Prices", as printed. The forests 𝔯 are the representatives, given in the data by their
codes. One of them is empty. The numbers X_𝔞 lie in [-0.7,3.25], and the inequality of (L2) holds
for all pairs. Each paid label 𝔟 has a nonempty representative 𝔞 and a list of inner gaps. Their
deletion leaves a forest D with |𝔞| vertices in which every closed interval of 𝔞 is closed. The
number f_𝔟 is at most the product f of the factors, and 0 < m_𝔟 ≤ B_𝔞 f_𝔟. -/
def L2Printed : Prop :=
  ∃ 𝔯 : Rep → Forest, (∀ 𝔞, Context.code (𝔯 𝔞) = rep 𝔞) ∧ 𝔯 (origin none) = .nil ∧
    (∀ 𝔞, 0 < B 𝔞 ∧ -0.7 ≤ 0.98197 * px 𝔞 + 0.189 * py 𝔞 ∧
      0.98197 * px 𝔞 + 0.189 * py 𝔞 ≤ 3.25) ∧
    (∀ 𝔞 𝔠, B 𝔞 * B 𝔠 * Real.exp (px 𝔞 * px 𝔠 + py 𝔞 * py 𝔠) ≤
      𝓘 (𝔯 𝔞) 0 (nodes (𝔯 𝔞)) (𝔯 𝔠) 0 (nodes (𝔯 𝔠))) ∧
    ∀ j : PaidRow, ∃ (𝔟 D : Forest) (f : ℝ),
      nonemptyLabel 𝔟 ∧ Context.code 𝔟 = (row j).label ∧ 𝔯 (origin (some j)) ≠ .nil ∧
      Deletions 𝔟 (row j).path D f ∧ nodes D = nodes (𝔯 (origin (some j))) ∧
      (∀ K, Closed (𝔯 (origin (some j))) K → Closed D K) ∧
      (factorQ j : ℝ) ≤ f ∧ 0 < mass j ∧ mass j ≤ B (origin (some j)) * (factorQ j : ℝ)

private theorem code_empty : Context.code .nil = [] :=
  List.length_eq_zero_iff.mp (Context.code_length .nil)

private theorem empty_of_code {F : Forest} (h : Context.code F = []) : F = .nil := by
  have size : nodes F = 0 := (Context.code_length F).symm.trans (congrArg List.length h)
  cases F with
  | nil => rfl
  | node H G => simp [nodes] at size

private theorem whole_block (F : Forest) :
    part (Context.code F) 0 (nodes F) = Context.code F := by
  have start : part (Context.code F) 0 (nodes F) = (Context.code F).take (nodes F) := by
    simpa [part,Normal] using (Context.code_whole F).1.take (nodes F)
  rw [start]
  exact List.take_of_length_le (Context.code_length F).le

/-- 𝓘(𝔞,𝔞') for two forests, each taken as one block. -/
theorem 𝓘_whole (F F' : Forest) : 𝓘 F 0 (nodes F) F' 0 (nodes F') =
    paired z g₀ (Context.code F) (Context.code F') := by
  rw [𝓘_eq F F' le_rfl (Nat.zero_le _) le_rfl (Nat.zero_le _),whole_block,whole_block]

private theorem score_iff (𝔞 : Rep) : X 𝔞 ∈ Transport.scores ↔
    -0.7 ≤ 0.98197 * px 𝔞 + 0.189 * py 𝔞 ∧ 0.98197 * px 𝔞 + 0.189 * py 𝔞 ≤ 3.25 := by
  have e : 0.98197 * px 𝔞 + 0.189 * py 𝔞 = X 𝔞 := by
    unfold X Transport.project
    ring
  rw [e,show (-0.7 : ℝ) = -(7/10) by norm_num,show (3.25 : ℝ) = 13/4 by norm_num]
  exact Iff.rfl

private theorem inner_iff (p : Code) (ks : List ℕ) : (∀ t : Fin ks.length, 0 < ks.get t ∧
    ks.get t < (Copy.erases p (ks.take t.val)).length) ↔ Copy.inner p ks = true := by
  induction ks generalizing p with
  | nil => exact ⟨fun _ ↦ rfl,fun _ t ↦ Fin.elim0 t⟩
  | cons k ks ih =>
    rw [Copy.inner,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · intro h
      exact ⟨h ⟨0,Nat.succ_pos _⟩,(ih _).mp fun t ↦ h t.succ⟩
    · rintro ⟨first,rest⟩ ⟨t,ht⟩
      cases t with
      | zero => exact first
      | succ t => exact (ih _).mpr rest ⟨t,Nat.lt_of_succ_lt_succ ht⟩

/-- **The printed condition (L2) is equivalent to the condition on the stored data.** -/
theorem L2_iff : L2 ↔ L2Printed := by
  constructor
  · rintro ⟨empty,reps,pairs,del⟩
    choose 𝔯 code using fun 𝔞 ↦ (reps 𝔞).1
    refine ⟨𝔯,code,empty_of_code ((code _).trans empty),fun 𝔞 ↦ ⟨(reps 𝔞).2.1,
      (score_iff 𝔞).mp (reps 𝔞).2.2⟩,fun 𝔞 𝔠 ↦ ?_,fun j ↦ ?_⟩
    · rw [𝓘_whole,code 𝔞,code 𝔠]
      exact pairs 𝔞 𝔠
    · obtain ⟨⟨𝔟,label,name⟩,ne,inside,wide,factor,pos,le⟩ := del j
      have ok : Copy.inner (Context.code 𝔟) (row j).path = true := by
        rw [name]
        exact (inner_iff _ _).mp inside
      obtain ⟨D,f,dels⟩ := exists_deletions 𝔟 ok
      obtain ⟨_,last,prod⟩ := deletions_eq dels
      have wide' : Wider (Context.code (𝔯 (origin (some j)))) (Context.code D) := by
        rw [code,last,name]
        exact wide
      obtain ⟨size,closed⟩ := (wider_iff _ _).mp wide'
      refine ⟨𝔟,D,f,label,name,fun e ↦ ne ?_,dels,size.symm,closed,?_,pos,le⟩
      · exact (code (origin (some j))).symm.trans ((congrArg Context.code e).trans code_empty)
      · rw [prod,name]
        exact factor
  · rintro ⟨𝔯,code,empty,range,pairs,paid⟩
    refine ⟨(code (origin none)).symm.trans ((congrArg Context.code empty).trans code_empty),
      fun 𝔞 ↦ ⟨⟨𝔯 𝔞,code 𝔞⟩,(range 𝔞).1,(score_iff 𝔞).mpr (range 𝔞).2⟩,
      fun 𝔞 𝔠 ↦ ?_,fun j ↦ ?_⟩
    · have p := pairs 𝔞 𝔠
      rw [𝓘_whole,code 𝔞,code 𝔠] at p
      exact p
    · obtain ⟨𝔟,D,f,label,name,ne,dels,size,closed,factor,pos,le⟩ := paid j
      obtain ⟨ok,last,prod⟩ := deletions_eq dels
      have wide := (wider_iff (𝔯 (origin (some j))) D).mpr ⟨size.symm,closed⟩
      rw [code,last,name] at wide
      rw [name] at ok
      rw [prod,name] at factor
      exact ⟨⟨𝔟,label,name⟩,fun e ↦ ne (empty_of_code ((code _).trans e)),
        (inner_iff _ _).mpr ok,wide,factor,pos,le⟩

/-- info: 'PaperLower.L2_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms L2_iff

end
end PaperLower
