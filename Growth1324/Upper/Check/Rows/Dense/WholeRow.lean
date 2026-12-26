import Growth1324.Upper.Check.Rows.Dense.FirstHalf
import Growth1324.Upper.Check.Rows.Dense.SecondHalf

/-! Both halves of the dense test of one row, for either tier. `batch_row` is an equality of
Booleans, so it carries refusals as well as acceptances. `batch_of_leaf` is what a leaf gives. -/
namespace RowLeaf
open Assembly Graph.Binding Graph.Binding.Mask Coefficient

section
variable {z : Sharded.Input} {a : BlockZ.PlanZ z} {v : ReadZ.PlanR a} {S : KeyPack.Store}

/-- `batchWord` of one address is `beforeWord` and `stores` of the same loaded row. -/
theorem batch_one (t : Bool) (i : BatchZ.Addr) : BatchZ.batchWord v S t [i] =
    (BatchZ.beforeWord v S t i (BatchZ.load a t i) &&
      BatchZ.stores _ (a.data t) (v.layout t) (a.constants t) (z.policy t)
        (fun _ : Fin 1 => BatchZ.load a t i) (GlobalCheck.payBook z.data) z.data.p
        (fun _ => i)) := by
  have one : ([i] : List BatchZ.Addr).get = fun _ => i :=
    funext fun b => List.mem_singleton.mp (List.get_mem [i] b)
  unfold BatchZ.batchWord
  simp only [BatchZ.addressesEq,BatchZ.lookupEq,one]
  refine congrArg₂ and ?_ rfl
  rw [Bool.eq_iff_iff,PayCheck.all_sites]
  exact ⟨fun h => h (0 : Fin 1),fun h _ => h⟩

variable {R : Rows} {i : BatchZ.Addr}

/-- The dense test of one row in terms of raw words. -/
theorem batch_row {T : Tier} {t : Bool}
    (h : Tied T (z.data.tiers t) (a.data t) (v.layout t) (a.constants t) (v.words t)
      (z.policy t)) (mode : v.mode t = true) (same : z.data.p.coarse i.val = t)
    (r : At v S T.z R i) (byte : R.use i.val < 256) :
    BatchZ.batchWord v S t [i] =
      (before T R i.val (R.row i.val) && signed T.z (rowOf T R i.val)) := by
  rw [batch_one,before_eq h mode same r,stores_eq h same r byte]

/-- With both tiers tied, the row picks its own. -/
theorem batch_tiers {T : Bool → Tier}
    (h : ∀ t, Tied (T t) (z.data.tiers t) (a.data t) (v.layout t) (a.constants t) (v.words t)
      (z.policy t)) (mode : ∀ t, v.mode t = true) (r : At v S (T (R.up i.val)).z R i)
    (byte : R.use i.val < 256) :
    BatchZ.batchWord v S (z.data.p.coarse i.val) [i] = row T R i.val := by
  have e := r.up
  rw [← e]
  exact batch_row (h _) (mode _) e.symm r byte

theorem fits_byte {q : Size} {w : P9Leaf.Row} (h : fitsRow q w = true) : w.use < 256 := by
  unfold fitsRow at h
  simp only [Bool.and_eq_true,Nat.blt_eq] at h
  exact h.2.2.1

/-- For matching row data and a tied tier in packed read mode, passing before and leaf gives a passing production batch and a nonzero use mask. -/
theorem batch_of_leaf {T : Tier} {t : Bool} {q : P9Leaf.Lanes}
    (h : Tied T (z.data.tiers t) (a.data t) (v.layout t) (a.constants t) (v.words t)
      (z.policy t)) (mode : v.mode t = true) (same : z.data.p.coarse i.val = t)
    (r : At v S T.z R i) (first : before T R i.val (R.row i.val) = true)
    (second : leaf T.z q (rowOf T R i.val) = true) :
    BatchZ.batchWord v S t [i] = true ∧ z.data.p.use i.val ≠ 0 := by
  have s := leaf_signed second
  have byte : R.use i.val < 256 := by
    unfold leaf at second
    simp only [Bool.and_eq_true] at second
    exact fits_byte second.2.1
  constructor
  · rw [batch_row h mode same r byte,first,s.1]
    rfl
  · rw [← r.use]
    exact Nat.one_le_iff_ne_zero.mp s.2.1
end

end RowLeaf
