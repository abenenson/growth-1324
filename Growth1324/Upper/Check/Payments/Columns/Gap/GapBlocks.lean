import Growth1324.Upper.Check.Payments.Columns.Gap.GapRows
import Growth1324.Upper.Check.Payments.Columns.ColumnBlocks
import Growth1324.Upper.Check.Walks.SitePayments

/-! A block of a packed free-gap column, read from stored rows.

The rows of the block are checked once for all 26 columns. The block of one column then reads only
the stored entries, and `PayBlocks.column_of_blocks` joins the blocks. -/
namespace GapRow
open PayWalk PayPack PayBlocks

variable {n : ℕ} {row : Fin n → List ℕ} {walk : Fin n → Walk n} {G : ℕ → List ℕ}

/-- Column `j` of the stored rows, without its bias. -/
def gap (G : ℕ → List ℕ) (j i : ℕ) : ℤ := (((G i)[j]?.getD 0 : ℕ) : ℤ) - gapOffset

/-- The row checks of states `a` to `a+m-1`. A state past the last one is refused. -/
def rowsOK (row : Fin n → List ℕ) (walk : Fin n → Walk n) (G : ℕ → List ℕ) (a m : ℕ) : Bool :=
  (List.range m).all fun k =>
    if h : a+k < n then rowOK row ⟨a+k,h⟩ (walk ⟨a+k,h⟩) (G (a+k)) else false

theorem rows_sound {a m : ℕ} (h : rowsOK row walk G a m = true) (i : Fin n) (lo : a ≤ i.val)
    (hi : i.val < a+m) : rowOK row i (walk i) (G i.val) = true := by
  have z := List.all_eq_true.mp h (i.val-a) (List.mem_range.mpr (by omega))
  have e : a+(i.val-a) = i.val := by omega
  have lt : a+(i.val-a) < n := by omega
  have q : (⟨a+(i.val-a),lt⟩ : Fin n) = i := Fin.ext e
  rw [dite_eq_left lt,q,e] at z
  exact z

/-- Row checks of neighbouring blocks join, so a block can be split over several theorems. -/
theorem rows_append {a m k : ℕ} (left : rowsOK row walk G a m = true)
    (right : rowsOK row walk G (a+m) k = true) : rowsOK row walk G a (m+k) = true := by
  rw [rowsOK,List.all_eq_true]
  intro i hi
  rw [List.mem_range] at hi
  by_cases lt : i < m
  · exact List.all_eq_true.mp left i (List.mem_range.mpr lt)
  have z := List.all_eq_true.mp right (i-m) (List.mem_range.mpr (by omega))
  have e : a+m+(i-m) = a+i := by omega
  rw [e] at z
  exact z

theorem gap_eq {i : Fin n} (h : rowOK row i (walk i) (G i.val) = true) (j : Fin 26) :
    extend (psi row walk) i.val j = gap G j.val i.val := by
  rw [extend,dite_eq_left i.isLt]
  exact row_sound h j

section Congruence
variable {s : ℕ} {β : ℤ} {f g : Packed.Vec}

/-- The builder reads only the states of its block. -/
theorem build_congr (fuel : ℕ) : ∀ m a, (∀ i, a ≤ i → i < a+m → f i = g i) →
    PayShift.build s β f fuel m a = PayShift.build s β g fuel m a := by
  induction fuel with
  | zero =>
    intro m a _
    rfl
  | succ fuel ih =>
    intro m a h
    by_cases h0 : m = 0
    · subst h0
      rfl
    by_cases h1 : m = 1
    · subst h1
      change (f a + β,|f a|) = (g a + β,|g a|)
      rw [h a le_rfl (Nat.lt_succ_self a)]
    rw [PayShift.build,PayShift.build,ite_eq_right h0,ite_eq_right h0,ite_eq_right h1,
      ite_eq_right h1]
    have left := ih (m/2) a fun i lo hi => h i lo (by omega)
    have right := ih (m-m/2) (a+m/2) fun i lo hi => h i (by omega) (by omega)
    dsimp only
    rw [left,right]

theorem part_congr {w : ℤ} {a m : ℕ} {b : ℤ} (h : ∀ i, a ≤ i → i < a+m → f i = g i) :
    part s β f w a m b = part s β g w a m b := by
  unfold part
  rw [build_congr m m a h]

theorem parts_congr {w : ℤ} : ∀ (l : Plan) (a : ℕ), (∀ i, a ≤ i → i < a+size l → f i = g i) →
    Parts s β f w a l → Parts s β g w a l
  | [], _, _, _ => trivial
  | p::l, a, h, q => by
    have e : part s β f w a p.1 p.2 = part s β g w a p.1 p.2 :=
      part_congr fun i lo hi => h i lo (by rw [size]; omega)
    exact ⟨e.symm.trans q.1,
      parts_congr l (a+p.1) (fun i lo hi => h i (by omega) (by rw [size]; omega)) q.2⟩

end Congruence

/-- One block of a free-gap column, from its row checks and the same block of the stored rows. -/
theorem part_of_rows {w b : ℤ} {a m : ℕ} (j : Fin 26) (fit : a+m ≤ n)
    (rows : rowsOK row walk G a m = true)
    (ok : part 480 gapOffset (gap G j.val) w a m b = true) :
    part 480 gapOffset (fun i => extend (psi row walk) i j) w a m b = true := by
  refine (part_congr fun i lo hi => ?_).trans ok
  exact gap_eq (i := ⟨i,by omega⟩) (rows_sound rows ⟨i,by omega⟩ lo hi) j

/-- A whole column from accepted rows at every state, the blocks of the stored rows and the join.
The row premise serves all 26 columns. -/
theorem column_of_rows (C : PayPack.Row) (j : Fin 26) (l : Plan)
    (rows : ∀ i : Fin n, rowOK row i (walk i) (G i.val) = true)
    (parts : Parts 480 gapOffset (gap G j.val) (C j).1 0 l)
    (join : joinOK 480 n gapOffset (C j) l = true) :
    PayShift.column 480 gapOffset (psi row walk) C j = true := by
  have both := join
  rw [joinOK,Bool.and_eq_true] at both
  have len : size l = n := (of_decide_eq_true both.1).1
  refine column_of_blocks 480 gapOffset _ C j l (parts_congr l 0 (fun i _ hi => ?_) parts) join
  rw [Nat.zero_add,len] at hi
  exact (gap_eq (i := ⟨i,hi⟩) (rows ⟨i,hi⟩) j).symm

/-- A column whose first block comes from stored rows. The other blocks and the join stay
premises. -/
theorem column_of_first {b : ℤ} {m : ℕ} (C : PayPack.Row) (j : Fin 26) (l : Plan) (fit : m ≤ n)
    (rows : rowsOK row walk G 0 m = true)
    (ok : part 480 gapOffset (gap G j.val) (C j).1 0 m b = true)
    (rest : Parts 480 gapOffset (fun i => extend (psi row walk) i j) (C j).1 m l)
    (join : joinOK 480 n gapOffset (C j) ((m,b)::l) = true) :
    PayShift.column 480 gapOffset (psi row walk) C j = true := by
  refine column_of_blocks 480 gapOffset _ C j ((m,b)::l) ⟨?_,?_⟩ join
  · exact part_of_rows j (by omega) rows ok
  · rw [Nat.zero_add]
    exact rest

/-- The column of the first `m` states alone. Its word holds only these states, so the one block
is the whole plan. -/
theorem column_of_start {b : ℤ} {m : ℕ} (C : PayPack.Row) (j : Fin 26) (fit : m ≤ n)
    (rows : rowsOK row walk G 0 m = true)
    (ok : part 480 gapOffset (gap G j.val) (C j).1 0 m b = true)
    (join : joinOK 480 m gapOffset (C j) [(m,b)] = true) :
    PayShift.column 480 gapOffset (fun i : Fin m => psi row walk (i.castLE fit)) C j = true := by
  refine column_of_blocks 480 gapOffset _ C j [(m,b)] ⟨?_,trivial⟩ join
  refine (part_congr fun i lo hi => ?_).trans ok
  have lt : i < m := by
    have z := hi
    rw [Nat.zero_add] at z
    exact z
  change extend (fun i : Fin m => psi row walk (i.castLE fit)) i j = gap G j.val i
  rw [extend,dite_eq_left lt]
  exact row_sound (rows_sound rows ⟨i,Nat.lt_of_lt_of_le lt fit⟩ lo hi) j

/-- The rows and walks of a real packet give its own free gap, by unfolding. -/
theorem packet_psi (x : Sharded.Input) (T : PayTab.TreeCache x) :
    PaySite.psi x T = psi (PayTab.rowAt x T) (PayTab.walkAt x T) := rfl

/-- The free-gap conjunct of `PaySite.pre` for one column of a real packet. -/
theorem packet_column (x : Sharded.Input) (T : PayTab.TreeCache x) (C : PayShare.Columns)
    (j : Fin 26) (l : Plan)
    (rows : ∀ i, rowOK (PayTab.rowAt x T) i (PayTab.walkAt x T i) (G i.val) = true)
    (parts : Parts 480 gapOffset (gap G j.val) (C.psi j).1 0 l)
    (join : joinOK 480 x.data.n gapOffset (C.psi j) l = true) :
    PayShift.column 480 gapOffset (PaySite.psi x T) C.psi j = true := by
  rw [packet_psi]
  exact column_of_rows C.psi j l rows parts join

end GapRow
