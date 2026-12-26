import Growth1324.Upper.Check.Rows.Dense.Windows.LocalWindow

/-! Batches and single rows against one row test, for any plan.

`batch_iff` is `BatchZ.batchSpec` for the once-decoded arm. Its one premise is the tier check
`ReadZ.shared`. The batch test does not evaluate that premise, and without its range guarantees
packed fields can carry into the next row. No row and no table is evaluated here. -/

namespace BatchZ
open Assembly Graph.Binding Graph.Binding.Mask Coefficient BlockZ Packed

variable {z : Sharded.Input} {a : PlanZ z} (v : ReadZ.PlanR a) (S : KeyPack.Store) (t : Bool)

theorem batch_iff (ok : ReadZ.shared a v t = true) (xs : List Addr) :
    batchWord v S t xs = true ↔
      ∀ i ∈ xs, beforeWord v S t i (load a t i) = true ∧ after a t i = true := by
  obtain ⟨ready,read⟩ := Bool.and_eq_true_iff.mp ok
  have inv := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp read).1).2
  have bounds (i : Addr) (u : beforeWord v S t i (load a t i) = true) :
      inputOK _ (a.constants t) (load a t i) = true := by
    simp only [beforeWord,Word22.strict_eq,beforeFree,Bool.and_eq_true] at u
    exact u.1.1
  have spec (pre : ∀ j, beforeWord v S t (xs.get j) (load a t (xs.get j)) = true) :=
    storesSpec _ (a.data t) (v.layout t) (a.constants t) (z.policy t)
      (fun j => load a t (xs.get j)) (GlobalCheck.payBook z.data) z.data.p xs.get inv ready
      (fun j => bounds _ (pre j))
  simp only [batchWord,addressesEq,lookupEq,Bool.and_eq_true,PayCheck.all_sites]
  constructor
  · rintro ⟨pre,st⟩ i mem
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp mem
    exact ⟨pre j,(spec pre).mp st j⟩
  · intro all
    have pre := fun j => (all _ (List.get_mem xs j)).1
    exact ⟨pre,(spec pre).mpr fun j => (all _ (List.get_mem xs j)).2⟩

/-- A batch is its rows, each as a batch of one. -/
theorem batch_rows (ok : ReadZ.shared a v t = true) (xs : List Addr) :
    batchWord v S t xs = true ↔ ∀ i ∈ xs, batchWord v S t [i] = true := by
  rw [batch_iff v S t ok]
  refine forall₂_congr fun i _ => ?_
  rw [batch_iff v S t ok]
  exact ⟨fun h j hj => by rw [List.mem_singleton.mp hj]; exact h,
    fun h => h i (List.mem_singleton_self i)⟩

/-- `run` cuts into groups of 64. The 16 in the windows bounds the number of groups. -/
theorem run_rows (ok : ReadZ.shared a v t = true) (xs : List Addr) (size : xs.length ≤ 1024) :
    run (batchWord v S t) 16 xs = true ↔ ∀ i ∈ xs, batchWord v S t [i] = true :=
  runSpec (batchWord v S t) (fun i => batchWord v S t [i]) 16 xs size
    fun ys _ _ _ => batch_rows v S t ok ys

/-- The single-row arm is the same two halves. Here the tier record must be the expected one. -/
theorem fixed_split (k : TierK) (ck : constsOK a t k = true) (i : Addr) :
    fixedWord v S t k i = (beforeWord v S t i (load a t i) && after a t i) := by
  refine (congrArg (fun u => fixedWord v S t u i) ((constsOK_iff a t k).mp ck)).trans ?_
  rw [fixedWord,beforeWord,Word22.strict_eq,Word22.strict_eq]
  unfold fixedAt beforeFree after storeZ normTest
  simp only [writeKEq,squareKEq,show (expected a t).sq.u = (a.constants t).u from rfl,
    show (expected a t).sq.m = (z.data.tiers t).r from rfl]
  -- Replacing the code does not change the vector, signs or allowance.
  rfl

/-- With checked constants and the shared check for the matching tier, a used row passes exactly when its singleton batch does. -/
theorem one_iff (K : Bool → TierK) (ck : Checked a K) (ok : ReadZ.shared a v t = true) (i : Addr)
    (live : z.data.p.use i.val ≠ 0) (same : z.data.p.coarse i.val = t) :
    oneWord v S K i = true ↔ batchWord v S t [i] = true := by
  have e : oneWord v S K i = fixedWord v S t (K t) i := by
    unfold oneWord
    rw [ite_eq_right live]
    cases t with
    | true => exact ite_eq_left same
    | false => exact ite_eq_right (by rw [same]; exact Bool.false_ne_true)
  rw [e,fixed_split v S t (K t) (ck t) i,batch_iff v S t ok,Bool.and_eq_true]
  exact ⟨fun h j hj => by rw [List.mem_singleton.mp hj]; exact h,
    fun h => h i (List.mem_singleton_self i)⟩

/-- The exact store half of a singleton. Each slot still uses the production mask,
output and product. There is no read guard in this half. -/
def storeOne (i : Addr) : Bool :=
  stores _ (a.data t) (v.layout t) (a.constants t) (z.policy t)
    (fun _ : Fin 1 => load a t i) (GlobalCheck.payBook z.data) z.data.p (fun _ => i)

/-- A decoder can supply the two singleton halves separately. No readiness premise
is needed for this decomposition itself. -/
theorem singleton_split (i : Addr) :
    batchWord v S t [i] = (beforeWord v S t i (load a t i) && storeOne v t i) := by
  have addr : ([i] : List Addr).get = fun _ => i :=
    funext fun j => List.mem_singleton.mp (List.get_mem [i] j)
  simp only [batchWord,addressesEq,lookupEq,addr]
  unfold storeOne
  refine congrArg (fun b => b && _) ?_
  rw [Bool.eq_iff_iff,PayCheck.all_sites]
  exact ⟨fun h => h ⟨0,Nat.zero_lt_one⟩,fun h _ => h⟩

end BatchZ
