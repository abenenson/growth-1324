module

public import Growth1324.Lower.MaskedJoins.Segment

@[expose] public section

namespace Growth1324.Lower.MaskedJoins
open TreeGaps Growth1324.Forest.Trace BlockRenewal
variable {B : Library}

/-- S is the remaining forest of the current block. J records all future
block choices, preserving indices even when their tree images agree. -/
def stops (S : Forest) (J : List (Index B)) (n : ℕ) :=
  ∃ k, n = size S + k ∧ AtEnd (fun i : Index B => vertices B i.val) J k

theorem stops_nil (J : List (Index B)) :
    stops [] J = AtEnd (fun i : Index B => vertices B i.val) J := by
  funext n
  simp [stops,size]

theorem stops_zero {S : Forest} {J : List (Index B)} : stops S J 0 ↔ S = [] := by
  constructor
  · rintro ⟨k,e,_⟩
    exact (ready_zero (H := [])).mp ⟨0,by omega,boundary_zero _⟩
  · rintro rfl
    rw [stops_nil]
    exact ⟨[],List.nil_prefix,rfl⟩

theorem stops_pop (a : Tree) (S : Forest) (J : List (Index B)) (n : ℕ) :
    stops (a::S) J (half a+n) ↔ stops S J n := by
  simp [stops,size_cons,add_assoc]

namespace ReadingMap
variable (L : ReadingMap B)

def row (S : Forest) (J : List (Index B)) := S ++ L.forest (shapes J)

theorem row_cons (I : Index B) (J : List (Index B)) :
    L.row [] (I::J) = L.row (L.forest I.val) J := by
  simp [row,forest,shapes]

theorem stops_cons (I : Index B) (J : List (Index B)) (n : ℕ) (hn : 0 < n) :
    stops [] (I::J) n ↔ stops (L.forest I.val) J n := by
  rw [stops_nil,stops,L.order_eq]
  constructor
  · rintro ⟨p,⟨t,e⟩,w⟩
    cases p with
    | nil => simp at w; omega
    | cons x p =>
      obtain ⟨rfl,f⟩ := List.cons.inj e
      exact ⟨_,w,p,⟨t,f⟩,rfl⟩
  · rintro ⟨_,w,p,⟨t,rfl⟩,rfl⟩
    exact ⟨I::p,⟨t,rfl⟩,w⟩

theorem stops_sub (S : Forest) (J : List (Index B)) (n : ℕ) :
    stops S J n → Boundary (L.row S J) n := by
  rintro ⟨_,rfl,p,⟨t,rfl⟩,rfl⟩
  refine ⟨S ++ L.forest (shapes p), L.forest (shapes t), ?_, ?_⟩
  · simp [row,forest,shapes]
  · rw [size_append,L.order_eq]
    congr 1
    induction p with
    | nil => rfl
    | cons i p ih =>
      rw [List.map_cons,List.sum_cons,ih]
      change vertices B i.val + vertices B (shapes p) = vertices B (i.val ++ shapes p)
      simp [vertices]

theorem initial (I : Index B) (J : List (Index B)) (s : Bits) :
    IsPrimitive L.test I J s ↔
      Accept [] (L.forest I.val) (L.row [] J) (stops [] J) false s := by
  rw [L.primitive_iff,Accept,ready_nil,L.ends_eq,stops_nil]
  rfl

theorem mask {A H S : Forest} {J : List (Index B)} {prev : Bool} {s : Bits} :
    Continue A H (L.row S J) (stops S J) prev s ↔
      Accept A H (L.row S J) (stops S J) prev s ∧ (A = [] → S = [] → s = []) := by
  have e : both (ends (ready A H) (stops S J)) [] ↔ A = [] ∧ S = [] :=
    and_congr ready_zero stops_zero
  rw [Continue,Residual,e,Accept,and_assoc]
  exact and_congr_right fun _ => and_congr_right fun _ => ⟨fun h a b => h ⟨a,b⟩,
    fun h ⟨a,b⟩ => h a b⟩

end ReadingMap
end Growth1324.Lower.MaskedJoins
