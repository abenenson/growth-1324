module

public import Growth1324.Lower.Finite.Prefixes.UnpaidExtensions

/-! # One marked measure for every occurrence of a profile

The finite payment rule is site independent. All other rows use the same
earlier measures, including the row immediately before the last gap.
-/
@[expose] public section
namespace Domino.Motif
open Finset Forest Predictor Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
open scoped Classical
noncomputable section

variable {κ : Type} {m : Menu} {B : Prices κ}

structure Assignment (m : Menu) (B : Prices κ) where
  seed : κ
  empty : B.code seed = []
  pos : 0 < B.budget seed
  pick : Code → Option κ
  valid : ∀ {p i}, pick p = some i → B.Assigned p i ∧
    ∃ f ∈ m.labels, f ≠ .nil ∧ Context.code f = p
  live : ∀ {i}, pick [1] = some i → 0 < B.budget i

namespace Assignment
variable (A : Assignment m B) (z d : ℝ)

def update (W : Code → κ → ℝ) (p : Code) : κ → ℝ :=
  match A.pick p with
  | some i => B.atom i
  | none => if p.length ≤ 1 then B.atom A.seed else Prices.step z d p W

def stage : ℕ → Code → κ → ℝ
  | 0 => fun _ ↦ B.atom A.seed
  | n+1 => A.update z d (stage n)

def table (p : Code) := A.stage z d (p.length+1) p

private theorem congr_update (p : Code) {U V : Code → κ → ℝ}
    (h : ∀ q : Code, q.length < p.length → U q = V q) :
    A.update z d U p = A.update z d V p := by
  unfold update
  cases A.pick p with
  | some => rfl
  | none =>
    simp only
    split
    · rfl
    rename_i len
    funext x
    rw [Prices.step,Prices.step,h _ (by rw [List.length_take]; omega)]
    congr 1
    refine sum_congr rfl fun t ht ↦ ?_
    rw [h _ (shorter (mem_filter.mp (mem_filter.mp ht).1).1).2]

private theorem stable (n : ℕ) (p : Code) (lt : p.length < n) :
    A.stage z d n p = A.table z d p := by
  induction n using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [stage,table,stage]
      apply A.congr_update
      intro q l
      exact (ih n (by omega) q (by omega)).trans (ih p.length lt q l).symm
/-- The length-indexed table is a fixed point of the update on every code. -/
theorem equation (p : Code) :
    A.table z d p = A.update z d (A.table z d) p := by
  conv_lhs => rw [table,stage]
  exact A.congr_update z d p (A.stable z d p.length)

theorem unpaid {p : Code} (no : A.pick p = none) (len : 1 < p.length) :
    A.table z d p = Prices.step z d p (A.table z d) := by
  rw [A.equation,update,no]
  exact ite_eq_right (not_le.mpr len)
/-- Every code receives a certified price row, including codes with no selected representative. -/
theorem rows (p : Code) : B.Row z d p (A.table z d p) := by
  rw [A.equation,update]
  cases h : A.pick p with
  | some i => exact .paid (A.valid h).1
  | none =>
    simp only
    split
    · exact .paid (.inl A.empty)
    apply Prices.Row.of_step
    · exact rows _
    exact fun t _ ↦ rows _
termination_by p.length
decreasing_by
  · rw [List.length_take]; omega
  · exact (shorter (mem_filter.mp (mem_filter.mp (by assumption)).1).1).2
/-- The row for `[1]` has a positive entry, whether the assignment selects a representative or uses its seed. -/
theorem first : ∃ i, 0 < A.table z d [1] i := by
  rw [A.equation,update]
  cases h : A.pick [1] with
  | some i => exact ⟨i,by simpa [Prices.atom] using A.live h⟩
  | none => exact ⟨A.seed,by simpa [Prices.atom] using A.pos⟩

theorem no_pick {p : Code} (h : width p p.length < p.length) : A.pick p = none := by
  cases e : A.pick p with
  | none => rfl
  | some i =>
    obtain ⟨f,_,_,rfl⟩ := (A.valid e).2
    exact False.elim (h.ne (Context.code_whole f).2)

theorem zero_seed : A.table z d [0] = B.atom A.seed := by
  rw [A.equation,update,A.no_pick (by decide : width [0] [0].length < [0].length)]
  rfl

theorem two_zero (x : κ) :
    A.table z d [0,0] x = (1 + retained z [] [] / d) * B.atom A.seed x := by
  rw [A.unpaid z d (A.no_pick (by decide : width [0,0] [0,0].length < [0,0].length))
    (by decide),Prices.step_zero (by decide) rfl]
  exact congrArg (fun w : κ → ℝ ↦ (1 + retained z [] [] / d) * w x) (A.zero_seed z d)

theorem three_zero (x : κ) :
    A.table z d [0,0,0] x = (1 + retained z [] [] / d)^2 * B.atom A.seed x := by
  have h : A.pick [0,0,0] = none := A.no_pick (by decide)
  rw [A.unpaid z d h (by decide),Prices.step_zero (by decide) rfl,pow_two,mul_assoc]
  exact congrArg ((1 + retained z [] [] / d) * ·) (A.two_zero z d x)

theorem ordinary_eq (p : Code) {i n : ℕ} (hi : i ≤ n) (hn : n < p.length) :
    Frozen.ordinary p z d i (n+1) =
      (if i = n then 1 + retained z [] [] / d else 0) +
      if n+1-width p (n+1) ≤ i then retained z (part p i (n+1)) [] / d else 0 := by
  let a : Index := ⟨n+1,n+1⟩
  let b : Index := ⟨n+1,i⟩
  have ha : a ∈ jumps p := Jump.mem_iff.mpr ⟨by simp [a],hn,Nat.sub_le ..,le_rfl⟩
  have hb : b ∈ jumps p ↔ n+1-width p (n+1) ≤ i := by
    rw [Jump.mem_iff]
    simp [b,hn,hi.trans (Nat.le_succ _)]
  have aux (t : Index) (ht : t ∈ jumps p) :
      (if t.1 = n+1 ∧ fromGap t = i then single z d p t else 0) =
      (if t = a then (if i = n then single z d p a else 0) else 0) +
      (if t = b then single z d p b else 0) := by
    obtain ⟨j,k⟩ := t
    have hk : k ≤ j := (bounds ht).2.2.2
    by_cases h : j = n+1
    · subst j
      by_cases e : k = n+1
      · subst k
        simp [a,b,fromGap,show i ≠ n+1 by omega,eq_comm]
      have le : k ≤ n := by omega
      by_cases f : k = i
      · subst k
        simp [a,b,fromGap,e,min_eq_left le]
      simp [a,b,fromGap,e,f,min_eq_left le]
    simp [a,b,h]
  rw [Frozen.ordinary,sum_congr rfl aux,sum_add_distrib,sum_ite_eq',sum_ite_eq',
    ite_eq_left ha,← add_assoc]
  simp only [hb]
  have e : label p a = [] := by simp [label,part,a,clip]
  unfold single
  rw [e]
  simp only [Nat.succ.injEq]
  by_cases h : i = n <;> simp [h,b,label]

variable [Fintype κ] (w : κ → ℝ)

def start := ∑ x, B.atom A.seed x * w x

/-- The singleton bill includes the seed even if no nonempty label is paid.
On longer intervals the same table is used in every subtracted term. -/
def debit (p : Code) :=
  if p.length = 1 then (∑ x, A.table z d p x * w x) - A.start w
  else ∑ x, (A.table z d p x - Prices.step z d p (A.table z d) x) * w x

theorem debit_zero {p : Code} (len : 0 < p.length) (no : A.pick p = none) :
    A.debit z d w p = 0 := by
  rw [debit]
  split
  · rename_i h
    rw [A.equation,update,no]
    simp [h,start]
  · rw [A.unpaid z d no (by omega)]
    simp

theorem block (p : Code) {j : ℕ} (hj : j ≤ p.length) (i : ℕ) :
    Jump.suffix (p.take j) i = part p i j := by
  simp only [Jump.suffix,List.length_take,min_eq_left hj,part,List.drop_take,
    List.take_take,min_self]

variable {g : ℕ} {r : ℝ} (hr : SmallRoot g r) (t : Frozen m) (f : Forest)

abbrev process :=
  t.driver f (M := A.table (Cuts.rate g) (den g r)) hr w

theorem bill {i n : ℕ} (hi : i ≤ n) (hn : n < nodes f) :
    let p := Context.code f
    (A.process w hr t f).bill i (n+1) =
      (if i = n then A.start w else 0) +
      if n+1-width p (n+1) ≤ i then
        A.debit (Cuts.rate g) (den g r) w (part p i (n+1)) else 0 := by
  intro p
  have len : n+1 ≤ p.length := by simpa [p,Context.code_length] using hn
  have l : (part p i (n+1)).length = n+1-i := by rw [length_part]; omega
  suffices h : (A.process w hr t f).bill i (n+1) =
      (if i = n then A.start w else 0) +
      A.debit (Cuts.rate g) (den g r) w (part p i (n+1)) by
    rw [h]
    congr 1
    split
    · rfl
    · apply A.debit_zero _ _ _ (p := part p i (n+1)) (by omega)
      apply A.no_pick
      rw [l,width_part _ _ _ _ le_rfl,show i+(n+1-i) = n+1 by omega]
      omega
  rcases hi.eq_or_lt with rfl|lt
  · let D := A.process w hr t f
    have e : (∑ k ∈ range (i+1), D.M i k * D.Q k (i+1)) = 0 :=
      sum_eq_zero fun k hk ↦ by rw [D.strict i k (Nat.le_of_lt_succ (mem_range.mp hk)),zero_mul]
    rw [Driver.bill,e,sub_zero,debit,ite_eq_left (by omega : (part p i (i+1)).length = 1),
      ite_eq_left rfl,add_sub_cancel]
    simp only [process,Frozen.driver,ite_eq_left (Nat.lt_succ_self _)]
    rw [block _ len]
  · have e := t.bill_step f (M := A.table (Cuts.rate g) (den g r)) hr w lt hn
    dsimp only at e
    rw [process,e,block _ len,debit,ite_eq_right (by omega : (part p i (n+1)).length ≠ 1),
      ite_eq_right lt.ne,zero_add]

end Assignment
end
end Domino.Motif
