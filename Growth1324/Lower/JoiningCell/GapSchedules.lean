module

public import Growth1324.Lower.JoiningCell.PreorderRanks
public import Mathlib.SetTheory.Cardinal.Finite

/-! # Gap schedules and their postorder reads

The gap of each root bounds the two subproblems. The root gap, the
child schedule, and the remaining schedule can each be recovered from
the read. Only pairs inside one tree can impose an ancestry constraint.
-/
@[expose] public section
namespace Domino.Checker.Direct.Cuts
open Forest Finset
noncomputable section

def Choices (p : Code) : Forest → ℕ → ℕ → Type
  | .nil, _, _ => Unit
  | .node c f, l, m => Σ j : ↥(Ico l (m+1)),
      Choices p c (floorGap p l j.val) j.val × Choices p f j.val m

instance finiteChoices (p : Code) (f : Forest) (l m : ℕ) : Finite (Choices p f l m) := by
  induction f generalizing l m with
  | nil => rw [Choices]; infer_instance
  | node c f hc hf =>
    rw [Choices]
    infer_instance

theorem card_choices (p : Code) (f : Forest) (l m : ℕ) :
    Nat.card (Choices p f l m) = place p f l m := by
  induction f generalizing l m with
  | nil => simp [Choices,place]
  | node c f hc hf =>
    rw [Choices,Nat.card_sigma,place]
    simp_rw [Nat.card_prod,hc,hf]
    exact sum_attach (Ico l (m+1)) (fun j ↦ place p c (floorGap p l j) j * place p f j m)

variable {p : Code} {c f : Forest} {l m i j : ℕ}

def readGap (p : Code) : (f : Forest) → (l m : ℕ) → Choices p f l m → ℕ → ℕ
  | .nil, _, _, _, _ => 0
  | .node c f, l, m, x, i =>
    if i < nodes c then readGap p c (floorGap p l x.1.val) x.1.val x.2.1 i else
    if i = nodes c then x.1.val else readGap p f x.1.val m x.2.2 (i-(nodes c+1))

abbrev gap (x : Choices p f l m) := readGap p f l m x

theorem recover (x y : Choices p f l m)
    (e : ∀ i < nodes f, gap x i = gap y i) : x = y := by
  induction f generalizing l m with
  | nil => exact Subsingleton.elim (α := Unit) x y
  | node c f hc hf =>
    change (Σ j : ↥(Ico l (m+1)), Choices p c (floorGap p l j.val) j.val ×
      Choices p f j.val m) at x y
    obtain ⟨v,a,b⟩ := x
    obtain ⟨u,d,s⟩ := y
    have hv : v = u := by
      apply Subtype.ext
      simpa [gap,readGap] using e (nodes c) (by rw [nodes]; omega)
    subst u
    have ha : a = d := by
      apply hc
      intro i hi
      simpa [gap,readGap,hi] using e i (by rw [nodes]; omega)
    have hb : b = s := by
      apply hf
      intro i hi
      have he := e (nodes c+1+i) (by rw [nodes]; omega)
      simpa [gap,readGap,show ¬ nodes c+1+i < nodes c by omega,
        show nodes c+1+i ≠ nodes c by omega] using he
    rw [ha,hb]

theorem gap_bounds (x : Choices p f l m) (hi : i < nodes f) :
    l ≤ gap x i ∧ gap x i ≤ m := by
  induction f generalizing l m i with
  | nil => simp [nodes] at hi
  | node c f hc hf =>
    rw [nodes] at hi
    have v := mem_Ico.mp x.1.property
    unfold gap
    rw [readGap]
    split_ifs with a b
    · have h := hc x.2.1 a
      unfold gap floorGap at h
      unfold floorGap
      omega
    · omega
    · have h := hf x.2.2 (i := i-(nodes c+1)) (by omega)
      unfold gap at h
      omega

theorem ordered (x : Choices p f l m) (ij : i < j) (hj : j < nodes f) :
    gap x i ≤ gap x j ∧
      (rank f j < rank f i → gap x j - width p (gap x j) ≤ gap x i) := by
  induction f generalizing l m i j with
  | nil => simp [nodes] at hj
  | node c f hc hf =>
    rw [nodes] at hj
    by_cases u : j < nodes c
    · have v := ij.trans u
      simpa [gap,readGap,rank,u,v] using hc x.2.1 ij u
    by_cases v : nodes c < i
    · have h := hf x.2.2 (i := i-(nodes c+1)) (j := j-(nodes c+1)) (by omega) (by omega)
      simpa [gap,readGap,rank,u,v.not_gt,v.ne',show j ≠ nodes c by omega] using h
    rcases lt_or_eq_of_le (le_of_not_gt v) with hi|hi
    · have h := gap_bounds x.2.1 hi
      have he := rank_lt hi
      unfold gap floorGap at h
      by_cases e : j = nodes c
      · simp only [gap,readGap,rank,ite_eq_right u,ite_eq_left e,ite_eq_left hi,floorGap]
        omega
      · have hk := gap_bounds x.2.2 (i := j-(nodes c+1)) (by omega)
        unfold gap at hk
        simp only [gap,readGap,rank,ite_eq_right u,ite_eq_right e,ite_eq_left hi,floorGap]
        omega
    · subst i
      have hk := gap_bounds x.2.2 (i := j-(nodes c+1)) (by omega)
      unfold gap at hk
      simp only [gap,readGap,rank,ite_eq_right u,ite_eq_right ij.ne',lt_self_iff_false,
        ite_false,ite_true]
      omega

variable {n : ℕ}

def profile (u : Cell m false) : Code :=
  part ((List.range m).map fun i ↦ Profile.width u (i+1)) 0 m

theorem profile_length (u : Cell m false) : (profile u).length = m := by
  simp [profile,length_part]

theorem width_profile (u : Cell m false) (hi : i ≤ m) :
    width (profile u) i = i - Profile.cut u i := by
  rw [profile,width_part _ _ _ _ (by omega),Nat.zero_add]
  cases i with
  | zero => simp [width]
  | succ i =>
    have h : i < m := hi
    simp [width,h,Profile.width]

theorem profile_whole (u : Cell m false) : Whole (profile u) := by
  refine ⟨normal_part _ _ _,?_⟩
  have h : Profile.cut u m = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply (Profile.cut_le u _ _).mpr
    intro a b _ _ e
    exact False.elim ((u.val a).isLt.not_ge e)
  rw [profile_length,width_profile u le_rfl,h,Nat.sub_zero]

def schedule (u : Cell m false) (e : nodes f = n)
    (x : Choices (profile u) f 0 m) :
    {v : Placement m n // Profile.Valid u (cell f e) v} := by
  let v : Fin n → Fin (m+1) := fun i ↦ ⟨gap x i.val,
    Nat.lt_succ_of_le (gap_bounds x (i.isLt.trans_eq e.symm)).2⟩
  have hv : Monotone v := by
    intro i j ij
    rcases ij.eq_or_lt with rfl|h
    · exact le_rfl
    exact (ordered x h (j.isLt.trans_eq e.symm)).1
  refine ⟨⟨v,hv⟩,?_⟩
  intro i j ji h
  have ht := i.isLt.trans_eq e.symm
  have h' := (ordered x ji ht).2 h
  rw [width_profile _ (gap_bounds x ht).2,Nat.sub_sub_self (Profile.bounded u _)] at h'
  exact h'

theorem schedule_injective (u : Cell m false) (e : nodes f = n) :
    Function.Injective (schedule u e) := by
  intro x y he
  refine recover x y fun i hi ↦ ?_
  exact congrArg (fun z ↦ (z.val.val ⟨i,hi.trans_eq e⟩).val) he

theorem all_le (u : Cell m false) (e : nodes f = n) :
    allAt (profile u) f ≤ multiplicity u (cell f e) := by
  rw [allAt,profile_length,← card_choices,Profile.count]
  exact Nat.card_le_card_of_injective _ (schedule_injective u e)

end
end Domino.Checker.Direct.Cuts
