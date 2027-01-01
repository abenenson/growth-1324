module

public import Growth1324.Lower.MaskedJoins.Branches
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

namespace Growth1324.Lower.MaskedJoins
open BlockRenewal
noncomputable section
variable {B : Library} {h : ℝ}

def needs (hh : PriceOK h) : Expr B → List (Expr B)
  | .add a b | .mul a b => [a,b]
  | .geom b => [operand hh b]
  | _ => []

structure Schedule (B : Library) (hh : PriceOK h) where
  count : ℕ
  label : Fin count → Expr B
  prior : ∀ i x, x ∈ needs hh (label i) → ∃ j : Fin count, j.val < i.val ∧ label j = x

namespace Schedule
variable {hh : PriceOK h}

def has (s : Schedule B hh) (x : Expr B) := ∃ i, s.label i = x

def extend (s : Schedule B hh) (x : Expr B) (ok : ∀ a ∈ needs hh x, s.has a) :
    Schedule B hh where
  count := s.count+1
  label := Fin.snoc (α := fun _ => Expr B) s.label x
  prior := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · intro a ha
      rw [Fin.snoc_last] at ha
      obtain ⟨k,e⟩ := ok a ha
      exact ⟨k.castSucc,k.isLt,by rw [Fin.snoc_castSucc,e]⟩
    · intro a ha
      rw [Fin.snoc_castSucc] at ha
      obtain ⟨k,l,e⟩ := s.prior _ _ ha
      exact ⟨k.castSucc,l,by rw [Fin.snoc_castSucc,e]⟩

def Can (hh : PriceOK h) (x : Expr B) :=
  ∀ s : Schedule B hh, ∃ t : Schedule B hh, s.has ≤ t.has ∧ t.has x

theorem many {α : Type} (f : α → Expr B) (l : List α) (a : ∀ i, Can hh (f i))
    (s : Schedule B hh) :
    ∃ t : Schedule B hh, s.has ≤ t.has ∧ ∀ i ∈ l, t.has (f i) := by
  induction l with
  | nil => exact ⟨s,le_rfl,by simp⟩
  | cons i l ih =>
    obtain ⟨t,st,b⟩ := ih
    obtain ⟨u,tu,c⟩ := a i t
    refine ⟨u,st.trans tu,?_⟩
    intro j e
    rcases List.mem_cons.mp e with rfl | m
    · exact c
    · exact tu _ (b j m)

theorem can_of_needs (x : Expr B) (a : ∀ y ∈ needs hh x, Can hh y) : Can hh x := by
  intro s
  have aux (l : List (Expr B)) (b : ∀ y ∈ l, Can hh y) :
      ∃ t : Schedule B hh, s.has ≤ t.has ∧ ∀ y ∈ l, t.has y := by
    induction l with
    | nil => exact ⟨s,le_rfl,by simp⟩
    | cons y l ih =>
      obtain ⟨t,st,c⟩ := ih (fun z e => b z (by simp [e]))
      obtain ⟨u,tu,d⟩ := b y (by simp) t
      refine ⟨u,st.trans tu,?_⟩
      intro z e
      rcases List.mem_cons.mp e with rfl | m
      · exact d
      · exact tu _ (c z m)
  obtain ⟨t,st,c⟩ := aux _ a
  refine ⟨t.extend x c,?_,Fin.last _,by simp [extend]⟩
  intro z hz
  obtain ⟨i,hi⟩ := st _ hz
  exact ⟨i.castSucc,by simp [extend,hi]⟩

theorem collect {α : Type} (f : α → Expr B) (l : List α) (a : ∀ i, Can hh (f i)) :
    Can hh (Expr.collect f l) := by
  induction l with
  | nil => exact can_of_needs _ (by simp [Expr.collect,Expr.lit,needs])
  | cons i l ih =>
    apply can_of_needs
    simp [Expr.collect,needs,a,ih]

theorem can_operand (hh : PriceOK h) (b : Bool) : Can hh (operand (B := B) hh b) := by
  unfold operand Expr.sum
  apply collect
  intro j
  cases b
  · exact can_of_needs _ (by simp [needs])
  · apply can_of_needs
    simp [needs]
    exact ⟨can_of_needs _ (by simp [needs]),can_of_needs _ (by simp [Expr.lit,needs])⟩

theorem can_all (hh : PriceOK h) (x : Expr B) : Can hh x := by
  induction x with
  | input | param => exact can_of_needs _ (by simp [needs])
  | add _ _ a b | mul _ _ a b => exact can_of_needs _ (by simp [needs,a,b])
  | geom b => exact can_of_needs _ (by simp [needs,can_operand])

end Schedule
end
end Growth1324.Lower.MaskedJoins
