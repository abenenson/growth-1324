module

public import Growth1324.Lower.Finite.Prices.Layout.StripSound

/-! # The header of a chart, split by rows and by columns

`Grid.header` tests the layout of every row and every column at once. Here it follows from the first
corner and from address tests on ranges of rows and of columns, in any number and any order of proof.
`Region.verify` then gives `verify` from the header and from checked regions of cells. The regions
join by `Region.rows` and `Region.cols`, so no new lemma about cells is needed.

No range reads a stored cell, except that the corner reads the first one.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Checker.Direct.Chart.Grid

variable {g : Grid} {h : Params} {a b c d e : ℕ}

/-- The part of `header` outside the two address tests. -/
def corner (g : Grid) (h : Params) : Bool :=
  Nat.blt 0 g.height && Nat.blt 0 g.breadth && (g.row 0).key.isEmpty && (g.col 0).key.isEmpty &&
    fits (g.data 0 0) && agrees (g.data 0 0) ⟨h.root,h.root⟩

/-- The address test of `layout` for row `i`. -/
def rowTest (g : Grid) (i : Nat) : Bool := ((g.row i).key.isEmpty == (i == 0)) && g.rowOk (g.row i)

/-- The address test of the rows `a, …, b-1`. -/
def rowsTest (g : Grid) (a b : Nat) : Bool := every (b-a) fun i ↦ atNat (a+i) g.rowTest
/-- The address test of the columns `c, …, d-1`. -/
def colsTest (g : Grid) (c d : Nat) : Bool := every (d-c) fun j ↦ atNat (c+j) g.colOk

/-- The rows `a, …, b-1` have correct addresses. -/
def Rows (g : Grid) (a b : ℕ) : Prop := ∀ i, a ≤ i → i < b → g.rowTest i = true
/-- The columns `c, …, d-1` have correct addresses. -/
def Cols (g : Grid) (c d : ℕ) : Prop := ∀ j, c ≤ j → j < d → g.colOk j = true

theorem rows_of (ok : g.rowsTest a b = true) : g.Rows a b := by
  simp only [rowsTest,every_iff,atNat_eq] at ok
  intro i ai ib
  have x := ok (i-a) (by omega)
  rwa [Nat.add_sub_of_le ai] at x

theorem cols_of (ok : g.colsTest c d = true) : g.Cols c d := by
  simp only [colsTest,every_iff,atNat_eq] at ok
  intro j cj jd
  have x := ok (j-c) (by omega)
  rwa [Nat.add_sub_of_le cj] at x

theorem Rows.join (left : g.Rows a b) (right : g.Rows b e) : g.Rows a e := by
  intro i ai ie
  rcases lt_or_ge i b with ib|bi
  · exact left i ai ib
  exact right i bi ie

theorem Cols.join (left : g.Cols c d) (right : g.Cols d e) : g.Cols c e := by
  intro j cj je
  rcases lt_or_ge j d with jd|dj
  · exact left j cj jd
  exact right j dj je

/-- Every row and every column must be covered. -/
theorem header_of (first : g.corner h = true) (rows : g.Rows 0 g.height)
    (cols : g.Cols 0 g.breadth) : g.header h = true := by
  simp only [corner,Bool.and_eq_true] at first
  obtain ⟨⟨⟨⟨⟨p,q⟩,r⟩,s⟩,t⟩,u⟩ := first
  have x : every g.height (fun i ↦ ((g.row i).key.isEmpty == (i == 0)) && g.rowOk (g.row i)) = true :=
    every_iff.mpr fun i hi ↦ rows i (Nat.zero_le _) hi
  have y : every g.breadth g.colOk = true := every_iff.mpr fun j hj ↦ cols j (Nat.zero_le _) hj
  simp only [header,layout,p,q,r,s,t,u,x,y,Bool.and_self]

/-- The split loses nothing: `header` holds exactly when all three parts hold. -/
theorem header_iff : g.header h = true ↔
    g.corner h = true ∧ g.Rows 0 g.height ∧ g.Cols 0 g.breadth := by
  refine ⟨fun ok ↦ ?_,fun ok ↦ header_of ok.1 ok.2.1 ok.2.2⟩
  simp only [header,layout,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨p,q⟩,r⟩,s⟩,x⟩,y⟩,t⟩,u⟩ := ok
  refine ⟨?_,fun i _ hi ↦ every_iff.mp x i hi,fun j _ hj ↦ every_iff.mp y j hj⟩
  simp only [corner,p,q,r,s,t,u,Bool.and_self]

/-- A tile that reads the grid itself. -/
theorem region_of (ok : g.tile h a b c d = true) : g.Region h a b c d :=
  tile_sound (keep := fun _ ↦ true) (source := g.data) (fun _ _ _ ↦ rfl)
    (by simp [sources,every_iff]) ok

/-- The premise `chart` of `stored_rows`, from ranges of rows, ranges of columns and joined regions. -/
theorem verify_of (first : g.corner h = true) (rows : g.Rows 0 g.height) (cols : g.Cols 0 g.breadth)
    (cells : g.Region h 1 g.height 0 g.breadth) : g.verify h = true :=
  cells.verify (header_of first rows cols)

end Domino.Checker.Direct.Chart.Grid
