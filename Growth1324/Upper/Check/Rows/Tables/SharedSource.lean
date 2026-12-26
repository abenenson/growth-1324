import Growth1324.Upper.Check.Rows.Tables.PointChecks

/-! Source tickets can use a common table or the first physical lane as
a representative of each of four families on a row. -/
namespace SliceGuard
open Folded.Order.Arithmetic Assembly Signed BoundaryParts Sharded Graph.Binding.Mask

variable {n u : ℕ}

/-- A finite collection checked by independent windows, including the tail. -/
structure Runs {u : ℕ} (f : Fin u → Bool) : Prop where
  windows : ∀ j, start j < u → window f j = true

theorem runs_iff {f : Fin u → Bool} : Runs f ↔ ∀ i, f i = true := by
  constructor
  · intro h i
    have b := (ownership (j := i.val / 4096)).mpr ⟨i.isLt,rfl⟩
    exact ((window_iff f).mp (h.windows _ (lt_of_le_of_lt b.1 i.isLt))).2 i rfl
  exact fun h => ⟨fun _ b => (window_iff f).mpr ⟨b,fun i _ => h i⟩⟩

def poolTest (pool : Fin u → Source) (i : Fin u) := SliceGuard.check (pool i)

def Uses (pool : Fin u → Source) (s : Slice) (t : ℕ) : Prop :=
  ∃ i, pool i = source s t

structure Binding (pool : Fin u → Source) (D : Tier n) : Prop where
  nearWords : ∀ z l, let k := D.idx l
                     let b := D.S k z
                     Uses pool (D.R k z) 60 ∧ Uses pool b.dotWord 60 ∧
                     Uses pool b.tokenWord 30 ∧ Uses pool b.sumWord 0
  upWords : ∀ z, Uses pool (D.rows z).value D.t ∧ Uses pool (D.rows z).returned 30

theorem fromPool {pool : Fin u → Source} {D : Tier n}
    (h : Runs (poolTest pool)) (links : Binding pool D) : Valid D := by
  have get {s t} (a : Uses pool s t) : spec (source s t) := by
    obtain ⟨i,b⟩ := a
    rw [← b]
    exact (check_iff _).mp (runs_iff.mp h i)
  constructor
  · intro z l
    obtain ⟨a,b,c,d⟩ := links.nearWords z l
    exact ⟨get a,get b,get c,get d⟩
  exact fun z => ⟨get (links.upWords z).1,get (links.upWords z).2⟩

structure Quartet where
  nearest : Source
  dot : Source
  token : Source
  sum : Source

def quartet (r : Slice) (b : Boundary) : Quartet :=
  ⟨source r 60,source b.dotWord 60,source b.tokenWord 30,source b.sumWord 0⟩

def fourOK (q : Quartet) : Bool :=
  (SliceGuard.check q.nearest && SliceGuard.check q.dot) && (SliceGuard.check q.token && SliceGuard.check q.sum)

theorem four_iff (r : Slice) (b : Boundary) :
    fourOK (quartet r b) = true ↔ Four r b := by
  simp only [fourOK,quartet,Bool.and_eq_true,check_iff,Four,and_assoc]

variable (D : Tier n)

def groupAt (z : Reserve n) (l : Fin D.m) : Quartet :=
  let k := D.idx l
  quartet (D.R k z) (D.S k z)

/-- No implication from equal inputs, tags, or addresses. -/
def Aligned : Prop := ∀ z l l', groupAt D z l = groupAt D z l'

/-- A single reference per nonempty row suffices as the equality target. -/
theorem aligned_iff : Aligned D ↔ ∀ z (p : 0 < D.m) l,
    groupAt D z l = groupAt D z ⟨0,p⟩ := by
  constructor
  · exact fun h z _ l => h z l _
  intro h z l l'
  have p := Nat.zero_lt_of_lt l.isLt
  exact (h z p l).trans (h z p l').symm

def first (z : Reserve n) : Bool :=
  if h : 0 < D.m then fourOK (groupAt D z ⟨0,h⟩) else true

def words (i : Fin (n*8)) : Bool :=
  let z := (rankRow n).symm i
  let r := D.rows z
  first D z && (SliceGuard.check (source r.value D.t) && SliceGuard.check (source r.returned 30))

theorem first_iff (h : Aligned D) (z : Reserve n) :
    first D z = true ↔ ∀ l, Four (D.R (D.idx l) z) (D.S (D.idx l) z) := by
  unfold first
  split
  next pos =>
    constructor
    · intro ok l
      rw [h z ⟨0,pos⟩ l] at ok
      exact (four_iff _ _).mp ok
    exact fun all => (four_iff _ _).mpr (all ⟨0,pos⟩)
  next empty =>
    exact ⟨fun _ l => False.elim (empty (Nat.zero_lt_of_lt l.isLt)),fun _ => rfl⟩

theorem words_iff (h : Aligned D) : Runs (words D) ↔ Valid D := by
  rw [runs_iff]
  simp only [words,Bool.and_eq_true,first_iff D h,check_iff]
  constructor
  · intro a
    constructor
    · intro z
      simpa only [Equiv.symm_apply_apply] using (a (rankRow n z)).1
    intro z
    simpa only [Equiv.symm_apply_apply,Two] using (a (rankRow n z)).2
  exact fun a _ => ⟨a.slots _,a.rows _⟩

/-- A structural route to the sharing proof. Selectors can repeat or
vary independently. The four sources must be common to the row. -/
theorem aligned_of (r d t s : Reserve n → Slice)
    (hr : ∀ z l, let a := D.R (D.idx l) z
                 a = select (source (r z) 60) a.lane)
    (hb : ∀ z l, let b := D.S (D.idx l) z
                 b = ⟨select (source (d z) 60) b.dotWord.lane,
                       select (source (t z) 30) b.tokenWord.lane,
                       select (source (s z) 0) b.sumWord.lane⟩) : Aligned D := by
  have key (z : Reserve n) (l : Fin D.m) :
      groupAt D z l = quartet (r z) ⟨d z,t z,s z⟩ := by
    unfold groupAt
    dsimp only
    rw [hr z l,hb z l]
    rfl
  exact fun z l l' => (key z l).trans (key z l').symm

end SliceGuard
