module

public import Growth1324.Lower.MaskedJoins.PathSum

@[expose] public section

namespace Growth1324.Lower.MaskedJoins
open BlockRenewal TreeGaps
open scoped Classical ENNReal
noncomputable section

abbrev Column := Forest → ℝ≥0∞
abbrev Mat := Forest → Column
def act (M : Mat) (f : Column) (S : Forest) := ∑' T, M S T * f T

namespace ReadingMap
variable {B : Library} (L : ReadingMap B) (v : Values B)

/-- After factorization a block can be chosen and paid in advance,
with its remaining letters read deterministically. The empty suffix
is the block boundary. We extend these rows to arbitrary suffixes. -/
def transition (D : Forest) : Mat := fun S T =>
  if S = [] then ∑' i : Index B, if L.forest i.val = node D :: T then nn v i else 0
  else if S = node D :: T then 1 else 0

def states (L : ReadingMap B) : Set Forest :=
  {S | ∃ i : Index B, ∃ n : ℕ, S = (L.forest i.val).drop n}

theorem states_finite [Finite (Index B)] : L.states.Finite := by
  let f : (Σ i : Index B, Fin ((L.forest i.val).length + 1)) → Forest :=
    fun z => (L.forest z.1.val).drop z.2.val
  refine (Set.finite_range f).subset ?_
  rintro _ ⟨i,n,rfl⟩
  let l := L.forest i.val
  refine ⟨⟨i,⟨min n l.length,Nat.lt_succ_of_le (min_le_right _ _)⟩⟩,?_⟩
  change l.drop (min n l.length) = l.drop n
  rcases le_total n l.length with le | le
  · rw [min_eq_left le]
  · rw [min_eq_right le,List.drop_length,List.drop_of_length_le le]

theorem origin : [] ∈ L.states :=
  ⟨single B,_,List.drop_length.symm⟩

theorem closed {D S T : Forest} (a : S ∈ L.states) (b : T ∉ L.states) :
    L.transition v D S T = 0 := by
  unfold transition
  split
  · refine Eq.trans (tsum_congr (g := fun _ => 0) ?_) (by simp)
    intro i
    split
    next e => exact (b ⟨i,1,by rw [e]; rfl⟩).elim
    · rfl
  · split
    next e =>
      obtain ⟨i,n,f⟩ := a
      refine (b ⟨i,n+1,?_⟩).elim
      rw [← List.drop_drop,← f,e]
      rfl
    · rfl

theorem pop (D E : Forest) (f : Column) (S : Forest) :
    act (L.transition v D) f (node E::S) = if D = E then f S else 0 := by
  have iff : node E = node D ↔ D = E := by
    constructor
    · intro eq
      simpa only [children_node] using congrArg children eq.symm
    · rintro rfl; rfl
  rw [act,tsum_eq_single S]
  · simp [transition,iff,ite_mul]
  · intro T ne
    simp [transition,Ne.symm ne]

def consume (D : Forest) (f : Column) : Forest → ℝ≥0∞
  | [] => 0
  | a::S => if D = children a then f S else 0

theorem start (D : Forest) (f : Column) :
    act (L.transition v D) f [] =
      ∑' i : Index B, nn v i * consume D f (L.forest i.val) := by
  simp only [act,transition,ite_true,← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  apply tsum_congr
  intro i
  cases L.forest i.val with
  | nil => simp [consume]
  | cons a S =>
    rw [← node_children a]
    rw [tsum_eq_single S]
    · have iff : node (children a) = node D ↔ D = children a := by
        constructor
        · intro e
          simpa only [children_node] using congrArg children e.symm
        · rintro rfl; rfl
      simp only [consume,children_node,List.cons.injEq,iff,and_true,ite_mul,mul_ite,
        zero_mul,mul_zero]
    · intro T ne
      simp [Ne.symm ne]

def matrixC (I : Forest) (e : ℕ) : Mat := fun S T =>
  MaskedJoins.C I e (fun D => L.transition v D S T)

theorem c_action (I : Forest) (e : ℕ) (f : Column) (S : Forest) :
    act (L.matrixC v I e) f S =
      ∑' d : MaskedJoins.Choices I e, act (L.transition v d.2.val) f S := by
  unfold act
  conv => rhs; rw [tsum_comm]
  apply tsum_congr
  intro T
  rw [ENNReal.tsum_mul_right,tsum_fintype]
  rfl

end ReadingMap
end
end Growth1324.Lower.MaskedJoins
