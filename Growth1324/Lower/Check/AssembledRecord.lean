module

public import Growth1324.Lower.FiniteHalf
public import Growth1324.Lower.Finite.Pages.CompleteRows
public import Growth1324.Lower.Finite.Labels.KeptRows
public import Growth1324.Lower.Finite.Runs.IntervalTable
public import Growth1324.Lower.Finite.Copies.Stored.LabelRecords

/-! # The finite record from its accepted pieces

`finite80_of_parts` builds `Finite80 P A x y r` for the scaled copies of a sheet. Its premises are tests on
tables and the conclusions of theorems that are proved elsewhere. All of them stand in its type.

Four joints did not fit as they stood, and each has its own section.

* The pages pay for the sources, but the record asks for the copies.
* The sheet indexes the list of codes, while the price menu indexes the list of code and mark pairs.
* `Sheet.table` has the exact product `tick/S * budget` as budget. `Shared` wants a whole number over 10^16.
  So the budget is rounded down. That is allowed, since `Copies` only bounds it from above.
* The assignment picks copies, and `PickTable` finds row numbers.

Points, exponents and discounts belong to the sources. A copy reads them through its source, so the payments
of a site are tested once for each source. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.Bind.Assembly
open Finset Forest Predictor Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
open Checker.Direct.Chart (menu xCoord yCoord RowsPaid wholeOk legal_of)
noncomputable section

/-! ## Sources in the order of their codes -/

section Sources
variable {ps : List (Code × Mark)}

abbrev sourceCodes (ps : List (Code × Mark)) : List Code := ps.map Prod.fst

/-- The place of a source in the price menu. -/
def home (i : Fin (sourceCodes ps).length) : Fin ps.length := i.cast (List.length_map _)

def markOf (i : Fin (sourceCodes ps).length) : Mark := (ps.get (home i)).2

/-- The price menu, counted by its list of codes. -/
def sources (ps : List (Code × Mark)) (legal : ∀ i, Whole (ps.get i).1) :
    Prices (Fin (sourceCodes ps).length) where
  code i := (menu ps legal).code (home i)
  budget i := (menu ps legal).budget (home i)
  score i j := (menu ps legal).score (home i) (home j)
  complete i := (menu ps legal).complete (home i)
  nn i := (menu ps legal).nn (home i)

variable {legal : ∀ i, Whole (ps.get i).1}

theorem sources_named (i : Fin (sourceCodes ps).length) :
    (sources ps legal).code i = (sourceCodes ps).getD i [] := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_map,
    List.getElem?_eq_getElem (show i.val < ps.length from (home i).2)]
  rfl

/-- A source budget is a whole number of ticks. -/
theorem sources_budget (i : Fin (sourceCodes ps).length) :
    (sources ps legal).budget i = tick ((markOf i).budget : ℤ) := by
  change ((markOf i).budget : ℝ)/((scale : ℕ) : ℝ) = _
  rw [tick,Int.cast_natCast]
  norm_num [scale]

/-- All rows of the pages, at the target and at any small root of the grid. -/
theorem menu_checked {r : ℝ} (root : SmallRoot Join.grid r) {n : ℕ}
    (paid : RowsPaid ps (1000000/11000001) (11000001/1000000 - joint (1000000/11000001) [] []) 0 n)
    (size : ps.length ≤ n) : (menu ps legal).Checked (Cuts.rate Join.grid) (den Join.grid r) := by
  refine RowsPaid.checked root ?_ size legal
  rw [den_eq root,rate_frac,inv_div]
  exact paid

theorem sources_checked {z d : ℝ} (test : (menu ps legal).Checked z d) : (sources ps legal).Checked z d :=
  fun i j ↦ test (home i) (home j)

end Sources

/-! ## Copies whose budgets are whole numbers -/

/-- Lower every budget to a whole number of ticks. Codes, sources and routes stay. -/
def wholeCopies {ι τ : Type} {b : Prices ι} {r : ℝ} (K : Prices.Copies r b τ) (n : τ → ℤ)
    (nn : ∀ t, 0 ≤ n t) (le : ∀ t, tick (n t) ≤ K.budget t) : Prices.Copies r b τ where
  src := K.src
  shape := K.shape
  budget t := tick (n t)
  factor := K.factor
  whole := K.whole
  nn t := tick_nn (nn t)
  route := K.route
  down t := (le t).trans (K.down t)

/-- The integer tests of `Copy.Floors.of_check` at the target grid. -/
def floorTest (S lo hi : ℕ) : Bool :=
  decide (0 < S ∧ Join.grid*lo*S ≤ unit*lo*lo+Join.grid*S*S ∧ 2*unit*lo < Join.grid*S ∧
    hi*(2*S-lo) ≤ S*S ∧ lo < 2*S)

theorem floors_of_test {S lo hi : ℕ} {r : ℝ} (root : SmallRoot Join.grid r) (ok : floorTest S lo hi = true) :
    Copy.Floors r S lo hi := by
  obtain ⟨a,b,c,d,e⟩ := of_decide_eq_true ok
  exact .of_check root a b c d e

section Sheet
variable {ps : List (Code × Mark)} {S lo hi : ℕ} (s : Copy.Sheet S lo hi (sourceCodes ps))
variable (seed : Fin (sourceCodes ps).length)

/-- `none` selects the seed source. A row selects its stored source. -/
def sourceOf : Option (Fin s.rows.length) → Fin (sourceCodes ps).length
  | none => seed
  | some i => ⟨s.rows[i].source,(s.row_good i).lt⟩

def markAt (t : Option (Fin s.rows.length)) : Mark := markOf (sourceOf s seed t)

/-- The budget of a copy: source budget times stored factor, rounded down. The seed keeps its own. -/
def budgetOf : Option (Fin s.rows.length) → ℤ
  | none => ((markOf seed).budget : ℤ)
  | some i => (((markAt s seed (some i)).budget*s.rows[i].tick/S : ℕ) : ℤ)

theorem budgetOf_nn (t : Option (Fin s.rows.length)) : 0 ≤ budgetOf s seed t := by
  cases t <;> exact Int.natCast_nonneg _

section Table
variable {r : ℝ} (root : SmallRoot Join.grid r) (floor : Copy.Floors r S lo hi)
variable (legal : ∀ i, Whole (ps.get i).1) (empty : (sources ps legal).code seed = [])

theorem budgetOf_le (t : Option (Fin s.rows.length)) :
    tick (budgetOf s seed t) ≤ (s.table root floor sources_named seed empty).budget t := by
  cases t with
  | none => exact ((s.seed_budget root floor sources_named seed empty).trans (sources_budget seed)).ge
  | some i =>
    refine le_of_le_of_eq ?_ (s.table_budget root floor sources_named seed empty i).symm
    rw [sources_budget]
    change (((_ : ℕ) : ℤ) : ℝ)/10^16 ≤ _/_*((((markAt s seed (some i)).budget : ℕ) : ℤ)/10^16 : ℝ)
    rw [Int.cast_natCast,Int.cast_natCast,mul_div_assoc']
    refine div_le_div_of_nonneg_right (Nat.cast_div_le.trans_eq ?_) (by positivity)
    rw [Nat.cast_mul]
    ring

/-- The copies of a sheet, with whole budgets. -/
def copiesOf : Prices.Copies r (sources ps legal) (Option (Fin s.rows.length)) :=
  wholeCopies (s.table root floor sources_named seed empty) (budgetOf s seed) (budgetOf_nn s seed)
    (budgetOf_le s seed root floor legal empty)

theorem copies_budget (t : Option (Fin s.rows.length)) :
    (copiesOf s seed root floor legal empty).prices.budget t = tick (budgetOf s seed t) := rfl

/-- **The price test of the copies**, from the pages of the sources. -/
theorem copies_checked {n : ℕ}
    (paid : RowsPaid ps (1000000/11000001) (11000001/1000000 - joint (1000000/11000001) [] []) 0 n)
    (size : ps.length ≤ n) :
    (copiesOf s seed root floor legal empty).prices.Checked (Cuts.rate Join.grid) (den Join.grid r) :=
  (copiesOf s seed root floor legal empty).prices_checked root (sources_checked (menu_checked root paid size))

def xAt (t : Option (Fin s.rows.length)) : ℝ := xCoord (ps := ps) (home (sourceOf s seed t))
def yAt (t : Option (Fin s.rows.length)) : ℝ := yCoord (ps := ps) (home (sourceOf s seed t))

theorem table_src (t : Option (Fin s.rows.length)) :
    (copiesOf s seed root floor legal empty).src t = sourceOf s seed t := by
  cases t <;> rfl

theorem copies_score (t u : Option (Fin s.rows.length)) :
    (copiesOf s seed root floor legal empty).prices.score t u =
      xAt s seed t*xAt s seed u+yAt s seed t*yAt s seed u := by
  change (sources ps legal).score ((copiesOf s seed root floor legal empty).src t)
    ((copiesOf s seed root floor legal empty).src u) = _
  rw [table_src,table_src]
  exact Chart.score_eq legal _ _

variable {m : Menu}

/-- Each label of the sheet picks its own row. -/
def assignmentOf (pos : 0 < (markOf seed).budget)
    (listed : ∀ e ∈ s.rows, ∃ f ∈ m.labels, digits f = e.label)
    (live : ∀ i, s.rows[i].label = [1] → 0 < budgetOf s seed (some i)) :
    Assignment m (copiesOf s seed root floor legal empty).prices :=
  copyAssignment (copiesOf s seed root floor legal empty) none rfl
    (sources_budget (legal := legal) seed).symm
    ((tick_pos (by exact_mod_cast pos)).trans_eq (sources_budget (legal := legal) seed).symm) s.pick
    (fun {p t} h ↦ by
      obtain ⟨i,rfl,hi⟩ := s.pick_label h
      obtain ⟨f,hf,e⟩ := listed _ (List.getElem_mem i.2)
      refine ⟨hi,f,hf,?_,(code_digits f).trans (e.trans hi)⟩
      rintro rfl
      exact (s.row_good i).1.1 (e.symm.trans rfl))
    (fun {t} h ↦ by
      obtain ⟨i,rfl,hi⟩ := s.pick_label h
      exact tick_pos (live i hi))

end Table

/-! ## Picks as copies and as row numbers -/

/-- The list that `Shared`, `RunFacts` and `BillLaw` read. -/
def picksOf : List (Code × Option (Fin s.rows.length)) :=
  (List.finRange s.rows.length).map fun i ↦ (s.rows[i].label,some i)

/-- The same list with row numbers, for `PickTable`. -/
def numbered : List (Code × ℕ) := (List.finRange s.rows.length).map fun i ↦ (s.rows[i].label,i.val)

private theorem pick_map {β : Type} (f : Fin s.rows.length → β) (p : Code) :
    pickOf ((List.finRange s.rows.length).map fun i ↦ (s.rows[i].label,f i)) p =
      ((List.finRange s.rows.length).find? fun i ↦ decide (s.rows[i].label = p)).map f := by
  have e : ((fun a : Code × β ↦ a.1 == p) ∘ fun i : Fin s.rows.length ↦ (s.rows[i].label,f i)) =
      fun i ↦ decide (s.rows[i].label = p) := funext fun i ↦ by
    rw [Bool.eq_iff_iff]
    simp
  rw [pickOf,List.find?_map,e,Option.map_map]
  rfl

theorem picksOf_eq (p : Code) : s.pick p = pickOf (picksOf s) p := (pick_map s some p).symm

/-- An accepted table of row numbers knows which codes are picked. -/
theorem paid_eq {t : Rule.PickTable ℕ} (ok : t.pickOk (numbered s) = true) (c : Code) :
    t.paid c = (pickOf (picksOf s) c).isSome := by
  rw [(Rule.PickTable.pickOk_law ok).paid_eq,numbered,picksOf,pick_map,pick_map,Option.isSome_map,
    Option.isSome_map]

end Sheet

/-! ## The runs at the target grid -/

/-- `run_facts` for parameters whose grid is the target. `keep` stays a premise. -/
theorem facts_of {κ : Type} {m : Menu} {B : Prices κ} {A : Assignment m B} {q : Params} {r : ℝ}
    {L : List (Code × κ)} {T : RunTable} {shelf : Shelf} {n : ℕ} (grid : q.g = Join.grid)
    (root : SmallRoot Join.grid r) (box : rootOK q n = true) (boxes : shelf.ok q = true)
    (pick : ∀ p, A.pick p = pickOf L p) (paths : PathLaw shelf.read L T)
    (keep : ∀ p, tick (T.keep p) ≤ coefficient Join.grid r p) : RunFacts A Join.grid r T := by
  rw [← grid] at root keep ⊢
  exact run_facts root box boxes pick paths keep

/-! ## One site -/

/-- What one site stores. The payments are those of the `n` sources. No proof is hidden here. -/
structure SiteData (n : ℕ) where
  chain : ChainTable
  /-- Slacks at depth zero. -/
  slack : Bool → Forest → ℤ
  /-- The row of the empty label. -/
  empty : ℕ → ℤ
  /-- The stored floor rows. -/
  kept : Forest → Option (ℕ → ℤ)
  power : ℕ
  point : Fin n → ℤ
  expo : Fin n → ℤ
  discount : Fin n → ℤ
  bills : BillTable

namespace SiteData
variable {n : ℕ} (D : SiteData n)

def floors (R : RateTable) : FloorTable := Rule.floorsBy D.chain R D.slack D.empty D.kept

/-- The kept rows of the shared index are of this form. -/
theorem floors_kept (t : Rule.KeptIndex) (R : RateTable) (place : Forest → Option ℕ) (word : ℕ → ℤ)
    (e : D.empty = word) (k : D.kept = t.rowAt place word) :
    D.floors R = t.floors D.chain R D.slack place word := by
  rw [floors,e,k,Rule.KeptIndex.floors]

/-- The charges that the plans of this site read. -/
def charges (codes : Forest → Code) (t : Rule.PickTable ℕ) (T : RunTable) : Forest → List (ℤ × ℤ) :=
  Rule.chargesOf codes t.paid T D.chain D.bills

/-- The site table over any copies. Points, exponents and discounts are read through the source. -/
def table {κ : Type} (src : κ → Fin n) (R : RateTable) (ch : Forest → List (ℤ × ℤ)) : SiteTable κ :=
  Rule.tableBy ⟨D.floors R,D.chain,D.power,fun t ↦ D.point (src t),fun t ↦ D.expo (src t),
    fun t ↦ D.discount (src t),D.bills,fun _ _ ↦ ⟨fun _ ↦ 0,fun _ ↦ ⟨fun _ ↦ 0,fun _ ↦ 0,fun _ ↦ 0⟩⟩⟩ R ch

end SiteData

/-! ## The record -/

section Record
variable {m : Menu} {ps : List (Code × Mark)} {S lo hi : ℕ} {r : ℝ}

/-- Everything that does not depend on the site, for any assignment that picks the rows of the sheet. -/
def sharedOf (P : LawPacket m) (s : Copy.Sheet S lo hi (sourceCodes ps)) (seed : Fin (sourceCodes ps).length)
    (root : SmallRoot Join.grid r) (floor : Copy.Floors r S lo hi) (legal : ∀ i, Whole (ps.get i).1)
    (empty : (sources ps legal).code seed = [])
    {A : Assignment m (copiesOf s seed root floor legal empty).prices}
    (pick : ∀ p, A.pick p = pickOf (picksOf s) p)
    {codes : Forest → Code} (codes_eq : ∀ f ∈ m.labels, codes f = Context.code f)
    {T : RunTable} (facts : RunFacts A Join.grid r T) :
    Shared P A (xAt s seed) (yAt s seed) Join.grid r where
  root := root
  picks := picksOf s
  picks_eq := pick
  codes := codes
  codes_eq := codes_eq
  budget := budgetOf s seed
  budget_eq _ := rfl
  xN t := (markAt s seed t).x
  yN t := (markAt s seed t).y
  x_eq t := by
    change (((markAt s seed t).x : ℤ) : ℝ)/100000000 = _
    norm_num
  y_eq t := by
    change (((markAt s seed t).y : ℤ) : ℝ)/100000000 = _
    norm_num
  runs := T
  facts := facts

/-- **The finite record.** Premises marked TEST are finite checks on tables. The others are conclusions of
theorems about the input data. The floor and walk tests use the same `P.rates`. -/
def finite80_of_parts (P : LawPacket m)
    -- TEST: the codes of the sources are complete profiles
    (whole : wholeOk ps = true)
    -- `RowsPaid`: the pages, `Chart.stored_rows` with `join` and `append`, for all rows
    {n : ℕ} (paid : RowsPaid ps (1000000/11000001) (11000001/1000000 - joint (1000000/11000001) [] []) 0 n)
    (size : ps.length ≤ n)
    -- TEST: coordinates of the sources
    (inside : ∀ i : Fin ps.length, RangeLaw (ps.get i).2.x (ps.get i).2.y)
    -- `root_ok`
    (root : SmallRoot Join.grid r)
    -- TEST: the two factor integers
    (factors : floorTest S lo hi = true)
    -- the sheet of copies, with its rows, row checks and distinct labels, and the seed index
    (s : Copy.Sheet S lo hi (sourceCodes ps)) (seed : Fin (sourceCodes ps).length)
    -- TEST
    (empty : (ps.get (home seed)).1 = []) (pos : 0 < (markOf seed).budget)
    -- TEST: every label of the sheet is a label of the menu, and a paid leaf has a positive budget
    (listed : ∀ e ∈ s.rows, ∃ f ∈ m.labels, digits f = e.label)
    (live : ∀ i, s.rows[i].label = [1] → 0 < budgetOf s seed (some i))
    -- the label reader
    {codes : Forest → Code} (codes_eq : ∀ f ∈ m.labels, codes f = Context.code f)
    -- TEST: the pick table finds the rows of the sheet
    {t : Rule.PickTable ℕ} (found : t.pickOk (numbered s) = true)
    -- TEST: root box, stored boxes and their use at every cut
    {q : Params} (grid : q.g = Join.grid) {k : ℕ} (box : rootOK q k = true)
    {shelf : Shelf} (boxes : shelf.ok q = true) {T : RunTable} (paths : PathLaw shelf.read (picksOf s) T)
    -- lower bounds for all retained sums, supplied for the stored table by KeepStore.low
    (keep : ∀ p, tick (T.keep p) ≤ coefficient Join.grid r p)
    -- TEST
    (keep_nn : ∀ f ∈ m.labels, 0 ≤ T.keep (codes f))
    -- TEST: the tree of labels, once for all sites
    {tree : Rule.Grove} (shape : tree.grows .nil = true) (cover : ∀ p ∈ m.labels, p ≠ .nil → p ∈ tree.labels)
    -- eighty sites
    (D : Fin 80 → SiteData ps.length)
    -- TEST: chain, slacks and floors
    (start : ∀ a, Rule.StartLaw (D a).chain (D a).empty) (first : ∀ a, 0 ≤ (D a).empty 0)
    (safe : ∀ a, ∀ f ∈ m.labels, f ≠ .nil → ∀ mode : Bool, ∀ d ∈ range 5,
      0 ≤ ((D a).floors P.rates).slack mode f d)
    (rows : ∀ a, ∀ f ∈ m.labels, Rule.rowOk ((D a).floors P.rates) (D a).kept f = true)
    (falls : ∀ a, ∀ f ∈ m.labels, Rule.fallOk ((D a).floors P.rates) f = true)
    -- TEST: payments, once for each source
    (pay : ∀ a, ∀ i : Fin ps.length, PayLaw (D a).power (shift (ps.get i).2.x (ps.get i).2.y a)
      ((D a).point i) ((D a).expo i) ((D a).discount i))
    -- the bill test
    (bills : ∀ a, BillLaw (picksOf s) none (budgetOf s seed) (fun t ↦ (D a).discount (home (sourceOf s seed t)))
      T (D a).chain (D a).bills)
    -- TEST: one walk for each site and mode
    (walks : ∀ a, ∀ mode : Bool, tree.walk P.rates ((D a).floors P.rates) (D a).chain ((D a).charges codes t T)
      mode (none,[]) = true) :
    Finite80 P
      (assignmentOf s seed root (floors_of_test root factors) (legal_of whole) empty pos listed live)
      (xAt s seed) (yAt s seed) r :=
  let Z := sharedOf P s seed root (floors_of_test root factors) (legal_of whole) empty
    (A := assignmentOf s seed root (floors_of_test root factors) (legal_of whole) empty pos listed live)
    (picksOf_eq s) codes_eq (facts_of grid root box boxes (picksOf_eq s) paths keep)
  { shared := Z
    test := copies_checked s seed root (floors_of_test root factors) (legal_of whole) empty paid size
    score := copies_score s seed root (floors_of_test root factors) (legal_of whole) empty
    range := fun i ↦ inside (home (sourceOf s seed i))
    tables := fun a ↦ (D a).table (fun t ↦ home (sourceOf s seed t)) P.rates ((D a).charges codes t T)
    laws := fun a ↦ Rule.site_of_walk Z (Rule.floorsBy_floor (rows a) (falls a))
      (Rule.floorsBy_chain P.rate_ok (start a) (safe a)) (fun i ↦ pay a (home (sourceOf s seed i))) (bills a)
      (Rule.floorsBy_low (first a) (rows a) (safe a)) keep_nn
      (fun f _ ↦ Rule.charges_law (paid_eq s found) f) shape cover (walks a) }

end Record

/-- A rate table satisfying `RateLaw` gives a packet with zero common floors. Each site supplies its own floors. -/
def packetOf {m : Menu} (R : RateTable) (ok : RateLaw m R) : LawPacket m where
  rates := R
  floors := ⟨fun _ _ _ ↦ 0,fun _ _ ↦ 0⟩
  rate_ok := ok
  floor_ok := fun _ _ _ _ ↦ ⟨fun _ ↦ le_rfl,le_rfl⟩

end
end Domino.Motif.Bind.Assembly
