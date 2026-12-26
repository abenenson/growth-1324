import Growth1324.Upper.Check.Rows.Tables.RangeCheck

/-! The shift is an index of the stored word. Cells are signed data supplied
alongside the claimed packs. The suffix supplies total functions even outside
the declared extent. Only selectors vary between slots on the same row. -/
namespace RowSource
open SliceGuard Folded.Order.Arithmetic Assembly Signed BoundaryParts

structure Word (shift : ℕ) where
  stride : ℕ
  count : ℕ
  cells : Vector (ℤ × Packed.Mode) count
  suffix : ℕ → ℤ × Packed.Mode
  bias : ℤ
  input : ℤ
  biasWord : ℤ
  offsets : ℕ
  mask : ℕ

variable {t m n : ℕ}

def cell (w : Word t) (j : ℕ) : ℤ × Packed.Mode :=
  if h : j < w.count then w.cells.get ⟨j,h⟩ else w.suffix j

def view (w : Word t) : Source :=
  ⟨t,w.stride,w.count,fun j => (cell w j).1,fun j => (cell w j).2,
    w.bias,w.input,w.biasWord,w.offsets,w.mask⟩

theorem inside (w : Word t) (i : Fin w.count) :
    ((view w).fields i.val,(view w).modes i.val) = w.cells.get i := by
  change cell w i.val = _
  unfold cell
  rw [dite_eq_left i.isLt]

theorem outside (w : Word t) (j : ℕ) (h : w.count ≤ j) :
    ((view w).fields j,(view w).modes j) = w.suffix j := by
  change cell w j = _
  unfold cell
  rw [dite_eq_right h.not_gt]

/-- Independent selectors. In particular a malformed sum selector must
still fail placement, and repeated selectors still have to pass every point. -/
structure Picks where
  nearest : ℕ
  dot : ℕ
  token : ℕ
  sum : ℕ

structure Row (m t : ℕ) where
  nearest : Word 60
  dot : Word 60
  token : Word 30
  sum : Word 0
  picks : Vector Picks m
  value : Word t
  returned : Word 30
  valueLane : ℕ
  returnLane : ℕ
  square : Square

def sources (a : Row m t) : Quartet :=
  ⟨view a.nearest,view a.dot,view a.token,view a.sum⟩

def closeAt (a : Row m t) (p : Picks) := select (view a.nearest) p.nearest

def edgeAt (a : Row m t) (p : Picks) : Folded.Order.Arithmetic.Boundary :=
  ⟨select (view a.dot) p.dot, select (view a.token) p.token, select (view a.sum) p.sum⟩

def budget (a : Row m t) : BudgetRow :=
  ⟨select (view a.value) a.valueLane,select (view a.returned) a.returnLane,a.square⟩

theorem same (a : Row m t) (p : Picks) :
    quartet (closeAt a p) (edgeAt a p) = sources a := rfl

theorem upwardSources (a : Row m t) :
    source (budget a).value t = view a.value ∧
    source (budget a).returned 30 = view a.returned := ⟨rfl,rfl⟩

/-- No per-lane slice supplier or alternate budget rows. -/
structure Deck (n : ℕ) where
  k : ℕ
  r : ℕ
  m : ℕ
  l : ℕ
  pick : Fin k ↪ Fin 26
  idx : Fin m ≃ Lane r k
  pack : Folded.Order.Plan
  A : Table (Col k) (Col k)
  H : Table (Fin r) (Col k)
  Z : Table (Fin r) (Col k)
  a : Col k → ℤ
  dual : Col k → ℤ
  z : ℕ
  X : Reserve n → Lane r k → ℤ
  word : Fin n → ℕ
  t : ℕ
  w : ℕ
  c : Table (Fin 8) (Fin 26)
  table : Vector (Row m t) (n*8)
  extra : Reserve n → Fin l → ℚ
  major : Reserve n → Fin l → ℚ

variable (D : Deck n)

def fetch (z : Reserve n) := D.table.get (rankRow n z)

def tier : Tier n :=
  ⟨D.k,D.r,D.m,D.l,D.pick,D.idx,D.pack,D.A,D.H,D.Z,D.a,D.dual,D.z,D.X,
    fun k z => let a := fetch D z
               closeAt a (a.picks.get (D.idx.symm k)),
    fun k z => let a := fetch D z
               edgeAt a (a.picks.get (D.idx.symm k)),
    D.word,D.t,D.w,D.c,fun z => budget (fetch D z),D.extra,D.major⟩

theorem physical (z : Reserve n) (l : Fin D.m) :
    let a := fetch D z
    let p := a.picks.get l
    (tier D).R (D.idx l) z = closeAt a p ∧ (tier D).S (D.idx l) z = edgeAt a p := by
  simp only [tier,Equiv.symm_apply_apply,and_self]

theorem group (z : Reserve n) (l : Fin D.m) :
    groupAt (tier D) z l = sources (fetch D z) := rfl

theorem alignment : Aligned (tier D) := fun _ _ _ => rfl

/-- Direct row check. No representative selector lookup. -/
def rowCheck (a : Row m t) : Bool :=
  (if 0 < m then fourOK (sources a) else true) &&
    (SliceGuard.check (view a.value) && SliceGuard.check (view a.returned))

def testSource (i : Fin (n*8)) : Bool := rowCheck (D.table.get i)

theorem representative (z : Reserve n) :
    SliceGuard.first (tier D) z =
      (if 0 < D.m then fourOK (sources (fetch D z)) else true) := by
  unfold SliceGuard.first
  by_cases h : 0 < (tier D).m
  · rw [dite_eq_left h,ite_eq_left (show 0 < D.m from h)]
    rfl
  rw [dite_eq_right h,ite_eq_right (show ¬0 < D.m from h)]

theorem test_eq (i : Fin (n*8)) : testSource D i = words (tier D) i := by
  dsimp only [words]
  rw [representative]
  change rowCheck (D.table.get i) = rowCheck (fetch D ((rankRow n).symm i))
  rw [fetch,Equiv.apply_symm_apply]

theorem valid_iff : Runs (testSource D) ↔ Valid (tier D) := by
  rw [← words_iff _ (alignment D),runs_iff,runs_iff]
  simp only [test_eq]

end RowSource
