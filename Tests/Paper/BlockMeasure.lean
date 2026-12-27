import Tests.Paper.Draws
import Tests.Paper.FirstHalf
import Growth1324.Lower.Finite.Copies.Gaps.OneInsertion

/-! # The measure of a block in the library, Section 4.3, equation (30)

The library stores one number for each paid label instead of each representative. Two paid labels can
have the same representative. The measure ν of the page at a representative is the sum of these
numbers over all paid labels with this representative. -/
namespace PaperLower
open Domino Domino.Motif Domino.Motif.Bind
open Domino.Checker Domino.Checker.Direct Domino.Checker.Direct.Cuts
open Domino.Motif.Bind.Ticks.Real (ps seed)
open Domino.Motif.Bind.Ticks.Full (sheet)
open Finset
noncomputable section

open Assembly

/-! ### The row that the library selects for a block -/

private theorem picked {l : List (Code × Checker.Mark)} {S lo hi : ℕ}
    (whole : Chart.wholeOk l = true) (factors : floorTest S lo hi = true)
    (s : Copy.Sheet S lo hi (sourceCodes l)) (z₀ : Fin (sourceCodes l).length)
    (empty : (l.get (home z₀)).1 = []) (pos : 0 < (markOf z₀).budget)
    (listed : ∀ e ∈ s.rows, ∃ f ∈ Rule.Real.menu.labels, digits f = e.label)
    (live : ∀ i, s.rows[i].label = [1] → 0 < budgetOf s z₀ (some i)) (p : Code) :
    (LowerTop.pickedOf (m := Rule.Real.menu) whole root_ok factors s z₀ empty pos listed
      live).pick p = s.pick p := rfl

private theorem seeded {l : List (Code × Checker.Mark)} {S lo hi : ℕ}
    (whole : Chart.wholeOk l = true) (factors : floorTest S lo hi = true)
    (s : Copy.Sheet S lo hi (sourceCodes l)) (z₀ : Fin (sourceCodes l).length)
    (empty : (l.get (home z₀)).1 = []) (pos : 0 < (markOf z₀).budget)
    (listed : ∀ e ∈ s.rows, ∃ f ∈ Rule.Real.menu.labels, digits f = e.label)
    (live : ∀ i, s.rows[i].label = [1] → 0 < budgetOf s z₀ (some i)) :
    (LowerTop.pickedOf (m := Rule.Real.menu) whole root_ok factors s z₀ empty pos listed
      live).seed = none := rfl

private theorem pick_sheet (p : Code) : LowerTop.assignment.pick p = sheet.pick p := by
  unfold LowerTop.assignment
  exact picked Rule.Real.whole Ticks.real_factors sheet seed Ticks.Full.seed_facts.1
    Ticks.Full.seed_facts.2.1 (Rule.Real.listed_menu Rule.Real.listed) Ticks.Full.live p

private theorem seed_none : LowerTop.assignment.seed = none := by
  unfold LowerTop.assignment
  exact seeded Rule.Real.whole Ticks.real_factors sheet seed Ticks.Full.seed_facts.1
    Ticks.Full.seed_facts.2.1 (Rule.Real.listed_menu Rule.Real.listed) Ticks.Full.live

private theorem budget_row (j : Option PaidRow) :
    LowerTop.prices.budget j = tick (budgetOf sheet seed j) := by rfl

private theorem budget_paid (j : PaidRow) : LowerTop.prices.budget (some j) = mass j := rfl

private theorem budget_seed : LowerTop.prices.budget none = B (origin none) := by
  rw [budget_row,tick,budgetOf,markOf,Int.cast_natCast,B,origin,sourceOf]

attribute [local irreducible] Domino.Motif.Bind.Ticks.Real.ps Domino.Motif.Bind.Ticks.Full.sheet

/-- The three cases of the library table. -/
private theorem table_pick {κ : Type} {m : Menu} {P : Jump.Prices κ}
    (A : Assignment m P) (c d : ℝ) {p : Code} {i : κ} (h : A.pick p = some i) :
    A.table c d p = P.atom i := by
  have e := A.equation c d p
  rw [Assignment.update,h] at e
  exact e

private theorem table_short {κ : Type} {m : Menu} {P : Jump.Prices κ}
    (A : Assignment m P) (c d : ℝ) {p : Code} (h : A.pick p = none) (len : p.length ≤ 1) :
    A.table c d p = P.atom A.seed := by
  have e := A.equation c d p
  rw [Assignment.update,h] at e
  exact e.trans (ite_eq_left len)

private theorem atom_sum {ι κ : Type} [Fintype ι] [DecidableEq κ] (P : Jump.Prices ι) (i : ι)
    (f : ι → κ) (x : κ) :
    ∑ j ∈ univ.filter (fun j ↦ f j = x), P.atom i j = pointMass (P.budget i) (f i) x := by
  classical
  unfold pointMass
  by_cases h : x = f i
  · rw [ite_eq_left h,sum_eq_single i]
    · exact ite_eq_left rfl
    · exact fun j _ ne ↦ ite_eq_right ne
    · have inside : i ∈ univ.filter (fun j ↦ f j = x) := mem_filter.mpr ⟨mem_univ i,h.symm⟩
      exact fun no ↦ absurd inside no
  · rw [ite_eq_right h]
    refine sum_eq_zero fun j hj ↦ ite_eq_right fun e ↦ h ?_
    rw [← e]
    exact (mem_filter.mp hj).2.symm

/-! ### The last jump of a trail in a block -/

private theorem code_empty : Context.code .nil = [] :=
  List.length_eq_zero_iff.mp (Context.code_length .nil)

private theorem block_length (F : Forest) {a b : ℕ} (hb : b ≤ nodes F) :
    (part (Context.code F) a b).length = b-a := by
  rw [length_part,Context.code_length]
  omega

private theorem block_width (F : Forest) {a b : ℕ} (hb : b ≤ nodes F) (ab : a ≤ b) :
    width (part (Context.code F) a b) (b-a) = min (nodes (gapForest F b)) (b-a) := by
  rw [width_part _ _ _ _ le_rfl,Nat.add_sub_cancel' ab,width_gap F hb]

private theorem block_take (F : Forest) {a b k : ℕ} (hb : b ≤ nodes F) (ab : a ≤ b)
    (hk : k ≤ b-a) : (part (Context.code F) a b).take k = part (Context.code F) a (a+k) := by
  have s : part (part (Context.code F) a b) 0 k = (part (Context.code F) a b).take k := by
    simpa [part,Normal] using (normal_part (Context.code F) a b).take k
  rw [← s,GapStep.part_part _ ab (hb.trans_eq (Context.code_length F).symm) (Nat.zero_le k) hk,
    Nat.add_zero]

private theorem terminal_iff {p : Code} {n e m k : ℕ} (len : p.length = n)
    (wid : width p n = min e n) (two : 2 ≤ n) :
    (⟨m,k⟩ : Jump.Index) ∈ Jump.terminal p ↔
      m = n ∧ n - min e n ≤ k ∧ k ≤ n ∧ 1 ≤ min k (n-1) := by
  rw [Jump.terminal,mem_filter,Jump.behind,mem_filter,Jump.mem_iff,len]
  change ((0 < m ∧ m ≤ n ∧ m - width p m ≤ k ∧ k ≤ m) ∧ 1 ≤ min k (m-1)) ∧ m = n ↔ _
  constructor
  · rintro ⟨⟨⟨_,_,lo,hi⟩,start⟩,e⟩
    rw [e] at lo hi start
    rw [wid] at lo
    exact ⟨e,lo,hi,start⟩
  · rintro ⟨e,lo,hi,start⟩
    rw [e,wid]
    exact ⟨⟨⟨by omega,le_rfl,lo,hi⟩,start⟩,rfl⟩

/-- The jumps that end at the last gap of a block (a,b] and do not begin at a: the jump of length
zero, and the closed intervals [i,b] with a < i < b. -/
private theorem terminal_block (F : Forest) {a b : ℕ} (hb : b ≤ nodes F) (long : a+1 < b) :
    Jump.terminal (part (Context.code F) a b) = insert (⟨b-a,b-a⟩ : Jump.Index)
      (((Ioo a b).filter (fun i ↦ Closed F ⟨i,b⟩)).image
        fun i ↦ (⟨b-a,i-a⟩ : Jump.Index)) := by
  ext ⟨m,k⟩
  rw [terminal_iff (block_length F hb) (block_width F hb (by omega)) (by omega),mem_insert,
    mem_image]
  constructor
  · rintro ⟨rfl,lo,hi,start⟩
    rcases hi.eq_or_lt with rfl|lt
    · exact .inl rfl
    · have closed : Closed F ⟨a+k,b⟩ :=
        ⟨show a+k ≤ b by omega,hb,show b-(a+k) ≤ nodes (gapForest F b) by omega⟩
      refine .inr ⟨a+k,mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega,by omega⟩,closed⟩,?_⟩
      exact congrArg (fun x ↦ (⟨b-a,x⟩ : Jump.Index)) (by omega : a+k-a = k)
  · rintro (e|⟨i,hi,e⟩)
    · have e₁ : m = b-a := congrArg Sigma.fst e
      have e₂ : k = b-a := congrArg (fun t : Jump.Index ↦ t.2) e
      exact ⟨e₁,by omega,by omega,by omega⟩
    · have e₁ : b-a = m := congrArg Sigma.fst e
      have e₂ : i-a = k := congrArg (fun t : Jump.Index ↦ t.2) e
      obtain ⟨range,closed⟩ := mem_filter.mp hi
      obtain ⟨lo,up⟩ := mem_Ioo.mp range
      have le : b-i ≤ nodes (gapForest F b) := closed.2.2
      exact ⟨e₁.symm,by omega,by omega,by omega⟩

private theorem last_jump (F : Forest) {a b : ℕ} (hb : b ≤ nodes F) (long : a+1 < b)
    (W : Code → ℝ) :
    ∑ t ∈ Jump.terminal (part (Context.code F) a b),
      Jump.single z g₀ (part (Context.code F) a b) t *
        W (Jump.before (part (Context.code F) a b) t) =
    η .nil * W (part (Context.code F) a (b-1)) +
      ∑ i ∈ (Ioo a b).filter (fun i ↦ Closed F ⟨i,b⟩),
        η (between F ⟨i,b⟩) * W (part (Context.code F) a i) := by
  rw [terminal_block F hb long,sum_insert,sum_image]
  · refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun i hi ↦ ?_)
    · have lab : Jump.label (part (Context.code F) a b) ⟨b-a,b-a⟩ = [] :=
        List.length_eq_zero_iff.mp (by
          rw [Jump.label,length_part]
          exact Nat.le_zero.mp ((Nat.min_le_left _ _).trans_eq (Nat.sub_self (b-a))))
      have prev : Jump.before (part (Context.code F) a b) ⟨b-a,b-a⟩ =
          part (Context.code F) a (b-1) := by
        have e : Jump.fromGap ⟨b-a,b-a⟩ = b-a-1 := Nat.min_eq_right (Nat.sub_le _ _)
        rw [Jump.before,e,block_take F hb (by omega) (by omega),
          show a+(b-a-1) = b-1 by omega]
      rw [Jump.single,lab,prev,η_eq,code_empty]
    · obtain ⟨range,closed⟩ := mem_filter.mp hi
      obtain ⟨lo,up⟩ := mem_Ioo.mp range
      have lab : Jump.label (part (Context.code F) a b) ⟨b-a,i-a⟩ =
          Context.code (between F ⟨i,b⟩) := by
        rw [interval_label F closed]
        exact Context.part_part lo.le up.le (hb.trans_eq (Context.code_length F).symm)
      have prev : Jump.before (part (Context.code F) a b) ⟨b-a,i-a⟩ =
          part (Context.code F) a i := by
        have e : Jump.fromGap ⟨b-a,i-a⟩ = i-a :=
          Nat.min_eq_left (show i-a ≤ b-a-1 by omega)
        rw [Jump.before,e,block_take F hb (by omega) (by omega),Nat.add_sub_cancel' lo.le]
      rw [Jump.single,lab,prev,η_eq]
  · intro i hi k hk e
    have hi' : i ∈ (Ioo a b).filter (fun i ↦ Closed F ⟨i,b⟩) := hi
    have hk' : k ∈ (Ioo a b).filter (fun i ↦ Closed F ⟨i,b⟩) := hk
    have lo := (mem_Ioo.mp (mem_filter.mp hi').1).1
    have lo' := (mem_Ioo.mp (mem_filter.mp hk').1).1
    have e' : i-a = k-a := eq_of_heq (Sigma.mk.inj_iff.mp e).2
    omega
  · intro h
    obtain ⟨i,hi,e⟩ := mem_image.mp h
    obtain ⟨lo,up⟩ := mem_Ioo.mp (mem_filter.mp hi).1
    have e' : i-a = b-a := eq_of_heq (Sigma.mk.inj_iff.mp e).2
    omega

/-! ### The measure of the page -/

private theorem free_pick (F : Forest) {a b : ℕ} (hb : b ≤ nodes F) (ab : a ≤ b)
    (free : ¬∃ j, PaidAt F a b j) :
    LowerTop.assignment.pick (part (Context.code F) a b) = none := by
  cases e : LowerTop.assignment.pick (part (Context.code F) a b) with
  | none => rfl
  | some t =>
    obtain ⟨G,_,ne,code⟩ := (LowerTop.assignment.valid e).2
    rw [pick_sheet] at e
    obtain ⟨j,_,lab⟩ := sheet.pick_label e
    have size : nodes G = b-a := by rw [← Context.code_length,code,block_length F hb]
    have pos : 0 < nodes G := by
      cases G with
      | nil => exact absurd rfl ne
      | node H K => simp [nodes]
    have full := (Context.code_whole G).2
    rw [code,block_length F hb,block_width F hb ab] at full
    have closed : Closed F ⟨a,b⟩ :=
      ⟨ab,hb,show b-a ≤ nodes (gapForest F b) by omega⟩
    exact absurd ⟨j,by omega,closed,lab.trans (interval_label F closed).symm⟩ free

private theorem paid_table (F : Forest) {a b : ℕ} {j : PaidRow} (h : PaidAt F a b j) :
    LowerTop.assignment.table z g₀ (part (Context.code F) a b) =
      LowerTop.prices.atom (some j) := by
  obtain ⟨_,closed,lab⟩ := h
  refine table_pick LowerTop.assignment z g₀ ?_
  have e : (row j).label = part (Context.code F) a b := lab.trans (interval_label F closed)
  rw [pick_sheet,← e]
  exact sheet.pick_row j

/-- **The measure ν of the page is the table of the library**, for every block (a,b] of F. The sum
runs over all paid labels with the representative 𝔞, and over the empty block if 𝔞 is empty. -/
theorem ν_table (F : Forest) {a b : ℕ} (hb : b ≤ nodes F) (ab : a ≤ b) (𝔞 : Rep) :
    ν F a b 𝔞 = ∑ r ∈ univ.filter (fun r : Option PaidRow ↦ origin r = 𝔞),
      LowerTop.assignment.table z g₀ (part (Context.code F) a b) r := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    by_cases paid : ∃ j, PaidAt F a b j
    · rw [ν,dite_eq_left paid,paid_table F paid.choose_spec,atom_sum,budget_paid]
    have no := free_pick F hb ab paid
    by_cases short : b ≤ a+1
    · rw [ν_short F paid short,table_short _ z g₀ no (by rw [block_length F hb]; omega),
        atom_sum,seed_none,budget_seed]
    have long : a+1 < b := Nat.lt_of_not_le short
    have step (r : Option PaidRow) :
        LowerTop.assignment.table z g₀ (part (Context.code F) a b) r =
          LowerTop.assignment.table z g₀ (part (Context.code F) a (b-1)) r +
          (η .nil * LowerTop.assignment.table z g₀ (part (Context.code F) a (b-1)) r +
            ∑ i ∈ (Ioo a b).filter (fun i ↦ Closed F ⟨i,b⟩), η (between F ⟨i,b⟩) *
              LowerTop.assignment.table z g₀ (part (Context.code F) a i) r) := by
      have u := congrFun (LowerTop.assignment.unpaid z g₀ no
        (by rw [block_length F hb]; omega)) r
      rw [Jump.Prices.step,last_jump F hb long
        (fun q ↦ LowerTop.assignment.table z g₀ q r),block_length F hb,
        block_take F hb ab (Nat.sub_le _ _),show a+(b-a-1) = b-1 by omega] at u
      exact u
    have each : ∀ i ∈ (Ioo a b).filter (fun i ↦ Closed F ⟨i,b⟩),
        η (between F ⟨i,b⟩) * ν F a i 𝔞 =
          ∑ r ∈ univ.filter (fun r : Option PaidRow ↦ origin r = 𝔞), η (between F ⟨i,b⟩) *
            LowerTop.assignment.table z g₀ (part (Context.code F) a i) r := by
      intro i hi
      obtain ⟨lo,up⟩ := mem_Ioo.mp (mem_filter.mp hi).1
      rw [ih i up (up.le.trans hb) lo.le,mul_sum]
    rw [ν_step F paid long,ih (b-1) (by omega) (by omega) (by omega),sum_congr rfl each,
      sum_comm,mul_sum,← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun r _ ↦ (add_assoc _ _ _).trans (step r).symm

/-- A sum over the representatives as a sum over the rows of the library. -/
theorem ν_sum (F : Forest) {a b : ℕ} (hb : b ≤ nodes F) (ab : a ≤ b) (f : Rep → ℝ) :
    ∑ 𝔞, ν F a b 𝔞 * f 𝔞 = ∑ r : Option PaidRow,
      LowerTop.assignment.table z g₀ (part (Context.code F) a b) r * f (origin r) := by
  rw [← sum_fiberwise univ origin]
  refine sum_congr rfl fun 𝔞 _ ↦ ?_
  rw [ν_table F hb ab,sum_mul]
  exact sum_congr rfl fun r hr ↦ by rw [(mem_filter.mp hr).2]

/-- The numbers ν_𝔟(𝔞) are not negative. -/
theorem ν_nonneg (F : Forest) {a b : ℕ} (hb : b ≤ nodes F) (ab : a ≤ b) (𝔞 : Rep) :
    0 ≤ ν F a b 𝔞 := by
  have h := (LowerTop.assignment.rows (Cuts.rate Join.grid) (den Join.grid root8)
    (part (Context.code F) a b)).nn root_ok
  rw [rate_z,den_value] at h
  rw [ν_table F hb ab]
  exact sum_nonneg fun r _ ↦ h r

/-- info: 'PaperLower.ν_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ν_table
/-- info: 'PaperLower.ν_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ν_sum
/-- info: 'PaperLower.ν_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ν_nonneg

end
end PaperLower
