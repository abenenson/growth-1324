import Growth1324.Upper.Check.Rows.Tables.DecodedWords

/-! `subwindow_word` for one window, from the graph row check (`Mask.blocksOK`) at its rows.

`BatchZ.subwindow_word` and `Gauge.windows_word` take the graph row check at all 392348 rows.
Nothing here changes them. The proofs below are theirs, with the premise only where it is used. -/

namespace BatchZ
open Assembly Graph.Binding Graph.Binding.Mask Coefficient BlockZ Packed

variable {z : Sharded.Input} {a : PlanZ z} (v : ReadZ.PlanR a) {S : KeyPack.Store}
  (K : Bool → TierK)

/-- The graph row check at one row. `Rows` asks for it everywhere. -/
def RowAt (z : Sharded.Input) (i : Addr) : Prop :=
  blockOK z.data.d z.data.p z.data.strict i.val = true

theorem fixed_free_at (can : Canonical a) {t : Bool} (k : TierK) {i : Addr} (ok : RowAt z i)
    (same : z.data.p.coarse i.val = t) : fixed a v t k i = fixedFree v t k i := by
  subst t
  have r : routeOK z.data.d z.data.p i.val (load a (z.data.p.coarse i.val) i).coarse
      (load a (z.data.p.coarse i.val) i).code = true := by
    rw [loadEq]
    exact (route_iff ok).mpr ⟨can.coarse i,can.code i⟩
  simp only [fixed,fixedFree,fixedAt,r,Bool.and_true]

theorem one_word_at (can : Canonical a) (sv : Served z S) {i : Addr} (ok : RowAt z i) :
    oneK a v K i = oneWord v S K i := by
  rw [← one_word v K can sv i]
  unfold oneK oneFree
  by_cases h : z.data.p.use i = 0
  · rw [ite_eq_left h,ite_eq_left h]
  · rw [ite_eq_right h,ite_eq_right h]
    cases e : z.data.p.coarse i with
    | true => exact fixed_free_at v can (K true) ok e
    | false => exact fixed_free_at v can (K false) ok e

theorem before_load_at (can : Canonical a) {t : Bool} {i : Addr} (ok : RowAt z i)
    (same : z.data.p.coarse i.val = t) :
    before a v t i (load a t i) = beforeFree a v t i (load a t i) := by
  subst t
  refine before_free a v _ ok ?_ ?_
  · rw [loadEq]
    exact can.coarse i
  · rw [loadEq]
    exact can.code i

theorem batch_word_at (can : Canonical a) (sv : Served z S) {t : Bool} {xs : List Addr}
    (h : ∀ i ∈ xs, z.data.p.coarse i.val = t) (ok : ∀ i ∈ xs, RowAt z i) :
    batch a v t xs = batchWord v S t xs := by
  rw [← batch_word v can sv h]
  have e (j : Fin xs.length) := before_load_at v can (ok _ (List.get_mem xs j))
    (h _ (List.get_mem xs j))
  simp only [batch,batchFree,addressesEq,lookupEq,e]

theorem all_on {f g : Addr → Bool} {xs : List Addr} (h : ∀ i ∈ xs, f i = g i) :
    xs.all f = xs.all g := by
  rw [Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
  exact forall₂_congr fun i hi => by rw [h i hi]

/-- A window of the row test equals the once-decoded one, by the graph row check at its rows. -/
theorem subwindow_word_at (can : Canonical a) (sv : Served z S) (j : ℕ)
    (ok : ∀ i ∈ span j, RowAt z i) : subwindowK a v K j = subwindowWord v S K j := by
  have single : ((span j).partition (choose z.data.p)).2.all (oneK a v K) =
      ((span j).partition (choose z.data.p)).2.all (oneWord v S K) := by
    refine all_on fun i hi => one_word_at v K can sv (ok i ?_)
    rw [List.partition_eq_filter_filter] at hi
    exact (List.mem_filter.mp hi).1
  have inner (i : Addr) (hi : i ∈ ((span j).partition (choose z.data.p)).1) : i ∈ span j := by
    rw [List.partition_eq_filter_filter] at hi
    exact (List.mem_filter.mp hi).1
  have up : run (batch a v true) 16
        (((span j).partition (choose z.data.p)).1.partition (tier z.data.p)).1 =
      run (batchWord v S true) 16
        (((span j).partition (choose z.data.p)).1.partition (tier z.data.p)).1 := by
    refine run_congr 16 _ fun ys sub => ?_
    have m (i : Addr) (hi : i ∈ ys) := sub i hi
    simp only [List.partition_eq_filter_filter (p := tier z.data.p)] at m
    exact batch_word_at v can sv (fun i hi => (List.mem_filter.mp (m i hi)).2)
      fun i hi => ok i (inner i (List.mem_filter.mp (m i hi)).1)
  have down : run (batch a v false) 16
        (((span j).partition (choose z.data.p)).1.partition (tier z.data.p)).2 =
      run (batchWord v S false) 16
        (((span j).partition (choose z.data.p)).1.partition (tier z.data.p)).2 := by
    refine run_congr 16 _ fun ys sub => ?_
    have m (i : Addr) (hi : i ∈ ys) := sub i hi
    simp only [List.partition_eq_filter_filter (p := tier z.data.p)] at m
    refine batch_word_at v can sv (fun i hi => ?_)
      fun i hi => ok i (inner i (List.mem_filter.mp (m i hi)).1)
    have n := (List.mem_filter.mp (m i hi)).2
    simp only [Function.comp_apply,Bool.not_eq_true'] at n
    exact n
  unfold subwindowK subwindowWord checkSpan spanWord
  dsimp only
  rw [single,up,down]

end BatchZ
