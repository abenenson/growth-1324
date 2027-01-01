module

public import Growth1324.Lower.MaskedJoins.Returns

@[expose] public section

namespace Growth1324.Lower.MaskedJoins.ReadingMap
open TreeGaps BlockRenewal
open scoped ENNReal Classical
noncomputable section
variable {B : Library} (L : ReadingMap B) {h : ℝ}

/-- Coefficient of the next return with X unchanged. -/
def loop (h : ℝ) (A : Forest) : Forest → ℝ
  | [] => 1
  | a::S => if [] = children a then offset h A * (permit A S * loop h A S) else 0

/-- Eliminate the remaining trees up to the first X consumption or
terminal acceptance. The recursive call always shortens this suffix. -/
def peel (h : ℝ) (A H : Forest) : Forest → Series B
  | [] => 0
  | a::S => fun J => ENNReal.ofReal (offset h A) *
      ((if [] = children a then L.base h A H S true J +
        ENNReal.ofReal (permit A S) * peel h A H S J else 0) +
        L.moves h A H S (children a) J)

theorem permit_nn (A S : Forest) : 0 ≤ permit A S := by
  unfold permit
  split <;> simp

theorem factor_nn (hh : 0 < h) (A : Forest) : 0 ≤ offset h A := by
  unfold offset
  split <;> positivity

theorem eliminate (hh : 0 < h) (A H S : Forest) (J : List (Index B)) :
    L.close h A H S J =
      L.peel h A H S J + ENNReal.ofReal (loop h A S) * L.close h A H [] J := by
  induction S with
  | nil => simp [peel,loop]
  | cons a S ih =>
    rw [peel,loop]
    have e := L.close_step hh A H S (children a) J
    rw [node_children,L.resume,ih] at e
    rw [e]
    by_cases b : [] = children a
    · simp only [b,ite_true,ENNReal.ofReal_mul (factor_nn hh A),
        ENNReal.ofReal_mul (permit_nn A S),mul_add,mul_assoc]
      ring
    · simp [b]

theorem eliminate_zero (hh : 0 < h) (A H : Forest) (v : Index B → ℝ) :
    total v (L.close h A H []) =
      (1 - ∑' i : Index B, nn v i * ENNReal.ofReal (loop h A (L.forest i.val)))⁻¹ *
      ∑' i : Index B, nn v i * total v (L.peel h A H (L.forest i.val)) := by
  apply total_return
  · exact empty_y
  · intro i J
    rw [L.close_start hh]
    exact L.eliminate hh _ _ _ _

theorem child_empty (a : Tree) : [] = children a ↔ half a = 1 := by
  have eq := half_node (children a)
  rw [node_children] at eq
  constructor
  · intro e
    rw [eq,← e]
    rfl
  · intro e
    exact (size_zero (by omega : size (children a) = 0)).symm

theorem loop_active (h : ℝ) {A : Forest} (ne : A ≠ []) (S : Forest) :
    loop h A S = if ∀ a ∈ S, half a = 1 then h ^ S.length else 0 := by
  induction S with
  | nil => simp [loop]
  | cons a S ih =>
    rw [loop,ih,List.length_cons,pow_succ']
    simp only [child_empty]
    by_cases e : half a = 1 <;> simp [e,permit,offset,ne,mul_ite]

theorem loop_idle (h : ℝ) (a : Tree) (S : Forest) : loop h [] (a::S) = 0 := by
  induction S generalizing a with
  | nil => simp [loop,permit]
  | cons b S ih => rw [loop,ih]; simp

def Singles (i : Index B) := ∀ a ∈ i.val, a = B.single

theorem loop_block (h : ℝ) (A : Forest) (i : Index B) :
    loop h A (L.forest i.val) =
      if A = [] then 0 else if Singles i then h ^ i.val.length else 0 := by
  by_cases e : A = []
  · subst A
    have ne : L.forest i.val ≠ [] := by simpa [forest] using i.property.1
    obtain ⟨a,S,eq⟩ := List.exists_cons_of_ne_nil ne
    rw [eq,loop_idle,ite_eq_left rfl]
  have iff : (∀ a ∈ L.forest i.val, half a = 1) ↔ Singles i := by
    simp only [forest,List.forall_mem_map,L.order,Singles]
    exact ⟨fun f a ha => L.unitShape i a ha (f a ha),fun f a ha => by rw [f a ha,B.one]⟩
  simp only [loop_active h e,iff]
  simp [forest,e]

end
end Growth1324.Lower.MaskedJoins.ReadingMap
