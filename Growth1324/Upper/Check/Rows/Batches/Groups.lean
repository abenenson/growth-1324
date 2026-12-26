import Growth1324.Upper.Check.Rows.Batches.DenseRows

open BlockZ
namespace BatchZ

/-- Process at most h nonempty groups of up to 64 addresses. A nonempty suffix at depth zero fails. -/
def run (f : List Addr → Bool) : ℕ → List Addr → Bool
  | 0, xs => xs.isEmpty
  | h+1, xs => if xs.isEmpty then true else f (xs.take 64) && run f h (xs.drop 64)

theorem runSpec (f : List Addr → Bool) (check : Addr → Bool) (h : ℕ) (xs : List Addr)
    (size : xs.length ≤ h * 64)
    (spec : ∀ ys : List Addr, ys ≠ [] → ys.length ≤ 64 → (∀ i ∈ ys, i ∈ xs) →
      (f ys = true ↔ ∀ i ∈ ys, check i = true)) :
    run f h xs = true ↔ ∀ i ∈ xs, check i = true := by
  induction h generalizing xs with
  | zero =>
    have e : xs = [] := List.length_eq_zero_iff.mp (by omega)
    simp [e,run]
  | succ h ih =>
    by_cases e : xs = []
    · simp [e,run]
    have pos : 0 < xs.length := List.length_pos_iff.mpr e
    have ne : xs.take 64 ≠ [] := by
      apply List.length_pos_iff.mp
      rw [List.length_take]
      omega
    have head := spec (xs.take 64) ne (by rw [List.length_take]; omega)
      (fun _ hi => List.mem_of_mem_take hi)
    have tail := ih (xs.drop 64) (by rw [List.length_drop]; omega)
      (fun ys hn hl mem => spec ys hn hl fun i hi => List.mem_of_mem_drop (mem i hi))
    have empty : xs.isEmpty ≠ true := by simp [e]
    rw [run,ite_eq_right empty,Bool.and_eq_true,head,tail]
    constructor
    · rintro ⟨a,b⟩ i hi
      rw [← List.take_append_drop 64 xs,List.mem_append] at hi
      exact hi.elim (a i) (b i)
    exact fun h => ⟨fun i hi => h i (List.mem_of_mem_take hi),
      fun i hi => h i (List.mem_of_mem_drop hi)⟩

def span (j : ℕ) : List Addr :=
  List.ofFn fun i : Fin (min 1024 (392348-1024*j)) => ⟨1024*j + i.val,by omega⟩

theorem spanSize (j : ℕ) : (span j).length = min 1024 (392348-1024*j) := by
  simp [span]

theorem member (j : ℕ) (i : Addr) : i ∈ span j ↔ i.val / 1024 = j := by
  rw [span,List.mem_ofFn]
  constructor
  · rintro ⟨a,rfl⟩
    dsimp
    omega
  intro h
  exact ⟨⟨i.val-1024*j,by omega⟩,Fin.ext (by dsimp; omega)⟩

end BatchZ
