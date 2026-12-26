module

public import Growth1324.Lower.Finite.Prices.Chart.Lanes.RowProgram

/-! # The tests that do not depend on the rows

`plan_of` and `zero_of` say what the two tests give. `part_join` proves a test over a range from tests
over two ranges that meet, so a long test can be closed in parts without a gap.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Checker.Direct.Chart.Whole.Rowwise

/-! ## Ranges -/

/-- The test `f` at `a, …, a+n-1`. -/
def part (f : Nat → Bool) (a n : Nat) : Bool := every n fun j ↦ atNat (Nat.add a j) f

section
variable {f : ℕ → Bool} {a m n : ℕ}

theorem part_iff : part f a n = true ↔ ∀ j, a ≤ j → j < a+n → f j = true := by
  simp only [part,Grid.every_iff,atNat_eq]
  refine ⟨fun ok j aj jn ↦ ?_,fun ok j hj ↦ ok (a+j) (Nat.le_add_right _ _) (Nat.add_lt_add_left hj a)⟩
  have x := ok (j-a) (by omega)
  rwa [show Nat.add a (j-a) = j from Nat.add_sub_of_le aj] at x

/-- The second range starts where the first one ends. -/
theorem part_join (left : part f a m = true) (right : part f (a+m) n = true) : part f a (m+n) = true := by
  rw [part_iff] at *
  intro j aj jn
  rcases Nat.lt_or_ge j (a+m) with lt|ge
  · exact left j aj lt
  · exact right j ge (by omega)

theorem part_all (ok : part f 0 n = true) : every n (fun j ↦ atNat j f) = true := by
  rw [part_iff] at ok
  exact Grid.every_iff.mpr fun j hj ↦ by rw [atNat_eq]; exact ok j (Nat.zero_le _) (by omega)

end

/-! ## The plan -/

variable {g : Grid} {q : Plan} {s : Store}

/-- The fields of `Plan.Fits` in one column. -/
theorem column_of {j : ℕ} (ok : columnOk g q j = true) :
    (g.col j).key.length ≤ 18 ∧ ((g.col j).x 0 = j ∧ (g.col j).y 0 = 0) ∧
    ((g.col j).x (g.col j).key.length = 0 ∧ (g.col j).y (g.col j).key.length = j) ∧
    (∀ v ≤ (g.col j).key.length, (g.col j).x v < g.breadth ∧ (g.col j).y v < g.breadth) ∧
    (0 < (g.col j).key.length →
      q.tail j = (g.col j).x 1 ∧ (g.col (q.tail j)).key.length+1 = (g.col j).key.length) ∧
    (q.turns j).Nodup ∧
    (∀ v ∈ q.turns j, (1 ≤ v ∧ v < (g.col j).key.length) ∧
      (g.col ((g.col j).y v)).x 1 = (g.col (q.tail j)).y (v-1)) ∧
    ∀ v, 1 ≤ v → v < (g.col j).key.length → (g.col j).x v = (g.col (q.tail j)).x (v-1) ∧
      (v ∉ q.turns j → (g.col j).y v = (g.col (q.tail j)).y (v-1)) := by
  simp only [columnOk,atNat_eq,Bool.and_eq_true,Bool.or_eq_true,Grid.every_iff,Nat.ble_eq,Nat.blt_eq,
    Nat.beq_eq,List.all_eq_true,List.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨len,x0⟩,y0⟩,xn⟩,yn⟩,reads⟩,tail⟩,once⟩,turns⟩,cuts⟩ := ok
  refine ⟨len,⟨x0,y0⟩,⟨xn,yn⟩,fun v hv ↦ reads v (Nat.lt_succ_of_le hv),?_,once,turns,?_⟩
  · intro pos
    rw [beq_off (Nat.ne_of_gt pos),Bool.cond_false,Bool.and_eq_true] at tail
    exact ⟨Nat.eq_of_beq_eq_true tail.1,Nat.eq_of_beq_eq_true tail.2⟩
  · intro v pos hv
    have c := cuts (v-1) (Nat.sub_lt_sub_right pos hv)
    rw [show Nat.succ (v-1) = v from Nat.succ_pred_eq_of_pos pos] at c
    refine ⟨c.1,fun out ↦ ?_⟩
    rcases c.2 with ⟨x,hx,e⟩|e
    · exact absurd (e ▸ hx) out
    · exact e

theorem plan_of (ok : planOk g q = true) : q.Fits g := by
  have c (j : ℕ) (hj : j < g.breadth) := column_of (g := g) (q := q) (j := j) (by
    have x := Grid.every_iff.mp ok j hj
    rwa [atNat_eq] at x)
  exact {
    size := fun j hj ↦ (c j hj).1
    reads := fun j hj ↦ (c j hj).2.2.2.1
    start := fun j hj ↦ (c j hj).2.1
    stop := fun j hj ↦ (c j hj).2.2.1
    tail := fun j hj ↦ (c j hj).2.2.2.2.1
    distinct := fun j hj ↦ (c j hj).2.2.2.2.2.1
    inner := fun j hj v hv ↦ ((c j hj).2.2.2.2.2.2.1 v hv).1
    right := fun j hj v a b ↦ ((c j hj).2.2.2.2.2.2.2 v a b).1
    same := fun j hj v a b ↦ ((c j hj).2.2.2.2.2.2.2 v a b).2
    turn := fun j hj v hv ↦ ((c j hj).2.2.2.2.2.2.1 v hv).2 }

/-! ## Row zero -/

/-- The test of `zeroOk` in one column. -/
def zeroAt (g : Grid) (s : Store) (j : Nat) : Bool := atNat (g.axis j) fun a ↦
  Nat.beq (s.total 0 j).lo (box (s.zero a)).lo && Nat.beq (s.total 0 j).hi (box (s.zero a)).hi

theorem zeroOk_eq : zeroOk g s = every g.breadth fun j ↦ atNat j (zeroAt g s) := rfl

theorem zero_of (ok : zeroOk g s = true) : RowZero g s := by
  intro j hj
  have x := Grid.every_iff.mp (zeroOk_eq ▸ ok) j hj
  rw [atNat_eq] at x
  simp only [zeroAt,atNat_eq,Bool.and_eq_true,Nat.beq_eq] at x
  exact congrArg₂ Box.mk x.1 x.2

end Domino.Checker.Direct.Chart.Whole.Rowwise
