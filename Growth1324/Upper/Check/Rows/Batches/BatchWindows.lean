import Growth1324.Upper.Check.Rows.Batches.Groups

open Graph.Binding.Mask BlockZ
namespace BatchZ

def dense (u : ℕ) : Bool :=
  decide (u ≠ 0 ∧ u < 256 ∧ 2 ≤ (List.range 8).countP u.testBit)

def choose (p : Plan) (i : Addr) := dense (p.use i)
def tier (p : Plan) (i : Addr) := p.coarse i

theorem partitionSpec (q check : Addr → Bool) (xs : List Addr) :
    (∀ i ∈ (xs.partition q).1, check i = true) ∧
    (∀ i ∈ (xs.partition q).2, check i = true) ↔ ∀ i ∈ xs, check i = true := by
  simp only [List.partition_eq_filter_filter,List.mem_filter,Function.comp_apply,Bool.not_eq_true']
  constructor
  · rintro ⟨a,b⟩ i hi
    cases e : q i with
    | false => exact b i ⟨hi,e⟩
    | true => exact a i ⟨hi,e⟩
  exact fun all => ⟨fun i h => all i h.1,fun i h => all i h.1⟩

variable {z : Sharded.Input} (a : PlanZ z) (v : ReadZ.PlanR a)

/-- Keep the partition and both dense runs common to the two single-row paths. -/
def checkSpan (single : Addr → Bool) (j : ℕ) :=
  let parts := (span j).partition (choose z.data.p)
  let groups := parts.1.partition (tier z.data.p)
  parts.2.all single &&
    run (batch a v true) 16 groups.1 &&
    run (batch a v false) 16 groups.2

def subwindow (j : ℕ) :=
  if j < 384 then checkSpan a v (ReadZ.item a v) j else false

theorem groupSpec (ok : ∀ t, ReadZ.shared a v t = true) (t : Bool) (xs : List Addr)
    (sz : xs.length ≤ 1024)
    (members : ∀ i ∈ xs, choose z.data.p i = true ∧ tier z.data.p i = t) :
    run (batch a v t) 16 xs = true ↔ ∀ i ∈ xs, ReadZ.item a v i = true := by
  apply runSpec _ _ _ _ sz
  intro ys _ _ sub
  apply batchSpec a v t (ok t)
  intro i hi
  obtain ⟨mode,ht⟩ := members i (sub i hi)
  simp only [choose,dense,decide_eq_true_eq] at mode
  exact ⟨ht,mode.1⟩

theorem splitSpec (ok : ∀ t, ReadZ.shared a v t = true) (xs : List Addr)
    (sz : xs.length ≤ 1024) (denseOnly : ∀ i ∈ xs, choose z.data.p i = true) :
    run (batch a v true) 16 (xs.partition (tier z.data.p)).1 = true ∧
    run (batch a v false) 16 (xs.partition (tier z.data.p)).2 = true ↔
      ∀ i ∈ xs, ReadZ.item a v i = true := by
  rw [← partitionSpec (tier z.data.p) (ReadZ.item a v) xs,List.partition_eq_filter_filter]
  apply and_congr
  · apply groupSpec a v ok true _ ((List.length_filter_le _ _).trans sz)
    intro i h
    exact ⟨denseOnly i (List.mem_filter.mp h).1,(List.mem_filter.mp h).2⟩
  apply groupSpec a v ok false _ ((List.length_filter_le _ _).trans sz)
  intro i h
  obtain ⟨m,e⟩ := List.mem_filter.mp h
  exact ⟨denseOnly i m,by simpa only [Function.comp_apply,Bool.not_eq_true'] using e⟩

theorem subSpec (ok : ∀ t, ReadZ.shared a v t = true) (j : ℕ) :
    subwindow a v j = true ↔ j < 384 ∧
      ∀ i : Addr, i.val / 1024 = j → ReadZ.item a v i = true := by
  by_cases valid : j < 384
  · let xs := span j
    let q := choose z.data.p
    have sz : (xs.partition q).1.length ≤ 1024 := by
      rw [List.partition_eq_filter_filter]
      exact (List.length_filter_le _ _).trans (by rw [show xs = span j from rfl,spanSize]; omega)
    have mode : ∀ i ∈ (xs.partition q).1, choose z.data.p i = true := by
      rw [List.partition_eq_filter_filter]
      exact fun i h => (List.mem_filter.mp h).2
    simp only [subwindow,checkSpan,Bool.and_eq_true,List.all_eq_true,valid,ite_true,true_and]
    rw [and_assoc,splitSpec a v ok _ sz mode,and_comm,partitionSpec]
    simp only [xs,member]
  simp [subwindow,valid]

end BatchZ
