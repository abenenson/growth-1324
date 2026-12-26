import Growth1324.Upper.Check.Rows.Dense.Windows.RowBank

/-! Controls exercise the actual chunker, mask arithmetic, rank gate and address
domain. The small literal reader below tests the bank interface in isolation.
It does not claim any numerical comparison for a production packet. -/

open Lean Elab Command in
run_cmd do
  if autoImplicit.get (← getOptions) then throwError "autoImplicit is on"

namespace BatchZ.WindowControls
open Graph.Binding Graph.Binding.Mask Bank

/-- No callback can hide a suffix beyond the group budget. -/
theorem enough_groups (f : List Addr → Bool) (h : ℕ) (xs : List Addr)
    (pass : run f h xs = true) : xs.length ≤ h * 64 := by
  induction h generalizing xs with
  | zero =>
    simp only [run,List.isEmpty_iff] at pass
    simp [pass]
  | succ h ih =>
    by_cases he : xs = []
    · simp [he]
    have nonempty : xs.isEmpty ≠ true := by simp [he]
    rw [run,ite_eq_right nonempty,Bool.and_eq_true] at pass
    have next := ih (xs.drop 64) pass.2
    rw [List.length_drop] at next
    omega

def sized (ys : List Addr) : Bool := decide (ys ≠ [] ∧ ys.length ≤ 64)

/-- Every nonempty callback is at most 64, and 16 callbacks suffice exactly
through length 1,024. -/
theorem capacity (xs : List Addr) : run sized 16 xs = true ↔ xs.length ≤ 1024 := by
  refine ⟨enough_groups sized 16 xs,fun small => ?_⟩
  refine (runSpec sized (fun _ => true) 16 xs small ?_).mpr (fun _ _ => rfl)
  exact fun _ ne le _ => iff_of_true (decide_eq_true ⟨ne,le⟩) (fun _ _ => rfl)

theorem full_and_overflow :
    run sized 16 (List.replicate 1024 0) = true ∧
    run (fun _ => true) 16 (List.replicate 1025 0) ≠ true := by
  refine ⟨(capacity _).mpr (Nat.le_of_eq List.length_replicate),fun h => ?_⟩
  have b := enough_groups _ _ _ h
  rw [List.length_replicate] at b
  omega

/-- A test that accepts exactly full batches must see the 65th row. -/
theorem remainder :
    run (fun ys => decide (ys.length = 64)) 16 (List.replicate 64 0) = true ∧
    run (fun ys => decide (ys.length = 64)) 16 (List.replicate 65 0) = false ∧
    run (fun ys => decide (ys.length = 64 ∨ ys.length = 35)) 16
      (List.replicate 163 0) = true := by
  decide +kernel

def probe {k : ℕ} (f : Fin k → ℤ) :=
  maskedTest (fun _ : Fin k => true) 2 1 (gather 3 f)

/-- Outside the range proof required by storesSpec, overflow can both
invent a failure and hide one. These are residual words, not packets. -/
theorem carries :
    probe (fun _ : Fin 1 => 8) = true ∧ probe (fun _ : Fin 1 => 1) = true ∧
    probe (fun i : Fin 2 => if i.val = 0 then 8 else 1) = false ∧
    probe (fun _ : Fin 1 => -1) = false ∧
    probe (fun i : Fin 2 => if i.val = 0 then 8 else -1) = true ∧
    probe (fun i : Fin 2 => if i.val = 0 then 0 else 1) = true := by
  decide +kernel

theorem both_ranks :
    rankOK rank = true ∧ rankOK (fun _ => 14) = false ∧
    rankOK (fun t => rank (!t)) = false ∧
    BlockZ.room 10 (rank true) 5 0 = true ∧ BlockZ.room 10 (rank false) 5 0 = false := by
  decide +kernel

def first : Addr := ⟨0,by decide⟩
def finalRow : Addr := ⟨392347,by decide⟩

theorem edges :
    (span 0).length = 1024 ∧ (span 382).length = 1024 ∧
    (span 383).length = 156 ∧ (span 384).length = 0 ∧
    first ∈ span 0 ∧ finalRow ∈ span 383 ∧ finalRow ∉ span 382 := by
  simp only [span_extent,member,first,finalRow]
  decide

/-- A single failure on the last address is invisible to all 383 earlier windows. -/
theorem omitted_last :
    (∀ j, j < 383 → ∀ i ∈ span j, i ≠ finalRow) ∧
    ¬ (∀ j, j < 384 → ∀ i ∈ span j, i ≠ finalRow) := by
  constructor
  · rintro j hj i hi rfl
    rw [member] at hi
    exact (Nat.ne_of_lt hj) (hi.symm.trans (by decide : finalRow.val / 1024 = 383))
  · intro h
    exact (all_spans (fun i => i ≠ finalRow)).mp h finalRow rfl

variable {z : Sharded.Input} {a : BlockZ.PlanZ z} (v : ReadZ.PlanR a)
  (S : KeyPack.Store) (K : Bool → TierK)

/-- The real guard rejects every empty out-of-range span. -/
theorem invalid (j : ℕ) (hj : 384 ≤ j) : subwindowWord v S K j = false := by
  rw [subwindowWord,ite_eq_right (Nat.not_lt.mpr hj)]

/-- Why activity is required for the singleton equivalence. -/
theorem skipped (i : Addr) (h : z.data.p.use i.val = 0) : oneWord v S K i = true := by
  rw [oneWord,ite_eq_left h]

theorem last_rejected (ck : Checked a K) (ok : ∀ t, ReadZ.shared a v t = true)
    (live : ∀ i ∈ span 383, z.data.p.use i.val ≠ 0)
    (bad : singleBatch v S finalRow = false) : subwindowWord v S K 383 ≠ true := by
  intro pass
  have good := ((subwindowWord_iff v S K ck ok 383 live).mp pass).2 finalRow
    ((member _ _).mpr (by decide))
  rw [bad] at good
  contradiction

/-! Synthetic literals. The first three addresses include a single, a fine
dense row and a coarse dense row. Their payloads distinguish the tiers. -/
def plan : Plan :=
  ⟨fun i => if i % 3 = 0 then 1 else 3,fun i => decide (i % 2 = 0),fun _ => 0,fun _ => false⟩

def words : KeyPack.Store := ⟨fun _ => 0,fun _ => 0,fun _ => 1⟩

def sample : Decoder Bool :=
  ⟨fun i => some (tier plan i),
   fun m w => decide (m = if w.coarse then 12 else 14),
   fun w => w.coarse == w.payload,fun w => w.payload == w.coarse⟩

def goodBank : Entries Bool := fun i => some (fromPlan plan words i (tier plan i))

theorem modes :
    choose plan first = false ∧ choose plan 1 = true ∧ tier plan 1 = false ∧
    choose plan 2 = true ∧ tier plan 2 = true := by
  decide +kernel

theorem sample_tied (i : Addr) : Tie sample goodBank plan words i :=
  ⟨tier plan i,rfl,rfl⟩

theorem all_positive :
    ∀ j, j < 384 → ∀ i ∈ span j, check sample goodBank i = true := by
  apply (all_spans (fun i => check sample goodBank i = true)).mpr
  intro i
  have bound : 0 < plan.use i.val ∧ plan.use i.val < 256 := by
    unfold plan
    dsimp only
    split <;> decide
  simp [Bank.check,goodBank,fromPlan,sample,rank,bound.1,bound.2,words]

theorem missing (i : Addr) :
    check sample (fun _ => none) i = false ∧ ¬ Tie sample (fun _ => none) plan words i := by
  simp [Bank.check,Tie]

theorem both_missing (i : Addr) :
    ¬ Tie { sample with read := fun _ => none } (fun _ => none) plan words i := by
  simp [Tie]

/-- A stale graph word still passes the local arithmetic. The independent
tie must reject it even though it is present and fits in 176 bits. -/
def stale : Entries Bool := fun _ => some ⟨0,true,1,2,true⟩

theorem stale_literal :
    check sample stale first = true ∧ ¬ Tie sample stale plan words first := by
  refine ⟨by decide +kernel, ?_⟩
  rintro ⟨x,_,h⟩
  have e := congrArg Literal.graph (Option.some.inj h)
  exact (by decide : (2 : ℕ) ≠ 1) e

theorem bad_literals :
    check sample (fun _ => some ⟨0,true,0,1,true⟩) first = false ∧
    check sample (fun _ => some ⟨0,true,256,1,true⟩) first = false ∧
    check sample (fun _ => some ⟨1,true,1,1,true⟩) first = false ∧
    check sample (fun _ => some ⟨0,true,1,2^176,true⟩) first = false ∧
    check sample (fun _ => some ⟨0,true,1,1,false⟩) first = false := by
  decide +kernel

#print axioms enough_groups
#print axioms capacity
#print axioms full_and_overflow
#print axioms remainder
#print axioms carries
#print axioms both_ranks
#print axioms edges
#print axioms omitted_last
#print axioms invalid
#print axioms skipped
#print axioms last_rejected
#print axioms modes
#print axioms sample_tied
#print axioms all_positive
#print axioms missing
#print axioms both_missing
#print axioms stale_literal
#print axioms bad_literals
end BatchZ.WindowControls
