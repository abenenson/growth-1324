import Growth1324.Upper.Check.Rows.Dense.Windows.LightBatches

/-! With checked constants, both shared checks and active rows, valid once-decoded windows pass exactly when the singleton tests pass at the addresses
in their spans. The partition is the checker's own partition. In particular no
assumed list of dense addresses, or of residual singletons, occurs in the result. -/

namespace BatchZ
open Graph.Binding Graph.Binding.Mask BlockZ

/-- Each address has a unique valid owner. -/
theorem owns_span (i : Addr) : ∃! j : ℕ, j < 384 ∧ i ∈ span j := by
  refine ⟨i.val / 1024, ⟨by omega, (member _ _).mpr rfl⟩, ?_⟩
  exact fun j h => ((member j i).mp h.2).symm

theorem span_extent (j : ℕ) :
    (span j).length = if j < 383 then 1024 else if j = 383 then 156 else 0 := by
  rw [spanSize]
  split_ifs <;> omega

theorem last_span (i : Addr) : i ∈ span 383 ↔ 392192 ≤ i.val ∧ i.val < 392348 := by
  rw [member]
  omega

theorem span_live (j : ℕ) : (span j).length > 0 ↔ j < 384 := by
  rw [spanSize]
  omega

/-- Quantifying over the guarded spans visits the full address type. -/
theorem all_spans (p : Addr → Prop) :
    (∀ j, j < 384 → ∀ i ∈ span j, p i) ↔ ∀ i, p i := by
  constructor
  · intro h i
    obtain ⟨j,⟨small,mem⟩,_⟩ := owns_span i
    exact h j small i mem
  exact fun h _ _ i _ => h i

variable {z : Sharded.Input} {a : PlanZ z} (v : ReadZ.PlanR a) (S : KeyPack.Store)

/-- The tier comes from this row of the plan. -/
def singleBatch (i : Addr) : Bool := batchWord v S (tier z.data.p i) [i]

theorem tier_run_iff (t : Bool) (ok : ReadZ.shared a v t = true) (xs : List Addr)
    (size : xs.length ≤ 1024) (same : ∀ i ∈ xs, tier z.data.p i = t) :
    run (batchWord v S t) 16 xs = true ↔ ∀ i ∈ xs, singleBatch v S i = true := by
  rw [run_rows v S t ok xs size]
  exact forall₂_congr fun i hi => by rw [singleBatch,same i hi]

theorem dense_runs_iff (ok : ∀ t, ReadZ.shared a v t = true) (xs : List Addr)
    (size : xs.length ≤ 1024) :
    run (batchWord v S true) 16 (xs.partition (tier z.data.p)).1 = true ∧
    run (batchWord v S false) 16 (xs.partition (tier z.data.p)).2 = true ↔
      ∀ i ∈ xs, singleBatch v S i = true := by
  rw [← partitionSpec (tier z.data.p) (singleBatch v S) xs,List.partition_eq_filter_filter]
  apply and_congr
  · apply tier_run_iff v S true (ok true) _ ((List.length_filter_le _ _).trans size)
    exact fun _ h => (List.mem_filter.mp h).2
  apply tier_run_iff v S false (ok false) _ ((List.length_filter_le _ _).trans size)
  intro i h
  simpa only [Function.comp_apply,Bool.not_eq_true'] using (List.mem_filter.mp h).2

variable (K : Bool → TierK)

/-- Both dense lists have length at most the span size. The complement is
handled by the active single-row arm. -/
theorem spanWord_iff (ck : Checked a K) (ok : ∀ t, ReadZ.shared a v t = true) (j : ℕ)
    (live : ∀ i ∈ span j, z.data.p.use i.val ≠ 0) :
    spanWord v S K j = true ↔ ∀ i ∈ span j, singleBatch v S i = true := by
  let q := choose z.data.p
  have size : ((span j).partition q).1.length ≤ 1024 := by
    rw [List.partition_eq_filter_filter]
    exact (List.length_filter_le _ _).trans (by rw [spanSize]; omega)
  have lone : ((span j).partition q).2.all (oneWord v S K) = true ↔
      ∀ i ∈ ((span j).partition q).2, singleBatch v S i = true := by
    rw [List.all_eq_true,List.partition_eq_filter_filter]
    exact forall₂_congr fun i hi =>
      one_iff v S (tier z.data.p i) K ck (ok _) i (live i (List.mem_filter.mp hi).1) rfl
  simp only [spanWord,Bool.and_eq_true]
  rw [and_assoc,dense_runs_iff v S ok _ size,lone,and_comm,partitionSpec]

/-- The guard is essential, since the unguarded list is empty after window 383. -/
theorem subwindowWord_iff (ck : Checked a K) (ok : ∀ t, ReadZ.shared a v t = true) (j : ℕ)
    (live : ∀ i ∈ span j, z.data.p.use i.val ≠ 0) :
    subwindowWord v S K j = true ↔ j < 384 ∧ ∀ i ∈ span j, singleBatch v S i = true := by
  by_cases hj : j < 384
  · rw [subwindowWord,ite_eq_left hj,and_iff_right hj,spanWord_iff v S K ck ok j live]
  simp [subwindowWord,hj]

/-- Both directions include the short final span. -/
theorem windows_iff_rows (ck : Checked a K) (ok : ∀ t, ReadZ.shared a v t = true)
    (live : ∀ i : Addr, z.data.p.use i.val ≠ 0) :
    (∀ j, j < 384 → subwindowWord v S K j = true) ↔
      ∀ i, singleBatch v S i = true := by
  rw [← all_spans (fun i => singleBatch v S i = true)]
  exact forall₂_congr fun j hj =>
    (subwindowWord_iff v S K ck ok j (fun i _ => live i)).trans (and_iff_right hj)

/-- The graph row check supplies activity at the same address. -/
theorem live_of_row {i : Addr} (ok : RowAt z i) : z.data.p.use i.val ≠ 0 :=
  Nat.pos_iff_ne_zero.mp (block_specification ok).2.1

/-- For canonical rows, a served store, checked constants and shared checks, only the graph checks within the span are needed. -/
theorem subwindowK_iff_rows (can : Canonical a) (sv : Served z S)
    (ck : Checked a K) (ok : ∀ t, ReadZ.shared a v t = true)
    (j : ℕ) (rows : ∀ i ∈ span j, RowAt z i) :
    subwindowK a v K j = true ↔ j < 384 ∧ ∀ i ∈ span j, singleBatch v S i = true := by
  rw [subwindow_word_at v K can sv j rows]
  exact subwindowWord_iff v S K ck ok j (fun i hi => live_of_row (rows i hi))

end BatchZ
