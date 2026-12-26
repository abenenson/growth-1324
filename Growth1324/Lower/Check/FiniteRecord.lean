module

public import Growth1324.Lower.Finite.Walks.TreeByPlaces
public import Growth1324.Lower.Check.SharedInputs
public import Growth1324.Lower.Check.MenuRecord
public import Growth1324.Lower.Finite.Sources.AllPayments
public import Growth1324.Lower.Finite.Sources.SameSources
public import Growth1324.Lower.Finite.Bills.SameCopies

/-! # The finite record at the real tables

`finite80_of_parts` with its shared premises filled in: the menu of 60,000 labels with its tree and codes, the common
rates, the 2,400 sources, the sheet of 59,649 copies with its seed and pick table, and the stored bills. Its statement
is unchanged. The site records are arguments. What is left stands in three places, and nothing of it is supplied here.

* `PaidRows`: the price rows of all sources (`Growth1324.Lower.Check.SharedInputs`).
* `RunSupply`: the boxes of the runs, the ends of the stored cuts, and the kept sums (`Growth1324.Lower.Check.SharedInputs`).
* `SiteTests` at each of the eighty sites: the start of the chain, the floor test at each nonempty place, and the walk
  over the tree in both modes.

A record must read the tables of its own site (`Reads`). `recordOf` makes such a record from the four columns that only
the site has. The other fields are filled in there, so they cannot come from another site. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.Bind.LowerTop
open Finset Forest Predictor Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
open Checker.Direct.Chart (wholeOk legal_of)
open Assembly
open Rule (widths StartLaw SiteRecord)
open Rule.Real (menu label tree Places place index commonRates common_law ratePos whole listed listed_menu)
open Ticks (real_factors)
open Ticks.Real (ps seed)
open Ticks.Full (sheet table_law seed_facts live picks found)
open BillTest.Real (chainAt)
noncomputable section

/-! ## The shared tables -/

/-- The common rates. Each site brings its own floors. -/
def packet : LawPacket menu := packetOf commonRates common_law

/-! The prices and the assignment of `finite80_of_parts` are named for any list of sources first. The real list is put
in afterwards, so that nothing unfolds it. -/

section Named
variable {m : Menu} {l : List (Code × Mark)} {S lo hi : ℕ} {r : ℝ}

/-- The prices of the copies, as `finite80_of_parts` has them. -/
abbrev pricesOf (whole : wholeOk l = true) (root : SmallRoot Join.grid r) (factors : floorTest S lo hi = true)
    (s : Copy.Sheet S lo hi (sourceCodes l)) (seed : Fin (sourceCodes l).length)
    (empty : (l.get (home seed)).1 = []) : Prices (Option (Fin s.rows.length)) :=
  (copiesOf s seed root (floors_of_test root factors) (legal_of whole) empty).prices

/-- The assignment of `finite80_of_parts`. -/
abbrev pickedOf (whole : wholeOk l = true) (root : SmallRoot Join.grid r) (factors : floorTest S lo hi = true)
    (s : Copy.Sheet S lo hi (sourceCodes l)) (seed : Fin (sourceCodes l).length)
    (empty : (l.get (home seed)).1 = []) (pos : 0 < (markOf seed).budget)
    (listed : ∀ e ∈ s.rows, ∃ f ∈ m.labels, digits f = e.label)
    (live : ∀ i, s.rows[i].label = [1] → 0 < budgetOf s seed (some i)) :
    Assignment m (pricesOf whole root factors s seed empty) :=
  assignmentOf s seed root (floors_of_test root factors) (legal_of whole) empty pos listed live

end Named

/-- The prices of the 59,649 sheet rows and the additional seed. -/
def prices : Prices (Option (Fin sheet.rows.length)) := pricesOf whole root_ok real_factors sheet seed seed_facts.1

/-- Each label of the sheet picks its own row. -/
def assignment : Assignment menu prices :=
  pickedOf whole root_ok real_factors sheet seed seed_facts.1 seed_facts.2.1 (listed_menu listed) live

/-! ## The record of one site -/

/-- The common record type for all sites, with the shared kept index and 2,400 sources. -/
abbrev Record := SiteRecord index 14743 ps.length

/-- **The record reads the tables of site `a`**: both numbers of the chain, points, exponents, discounts and bills. -/
structure Reads (a : Fin 80) (D : Record) : Prop where
  first : D.chain.a = chainAt a.val
  second : D.chain.b = 11125177934813463
  sources : SourceMarks.Draws (D.data place) 49 a SiteWords.Real.fees.get (SourceMarks.Full.point a)
    (SourceMarks.Full.expo a)
  bills : Holds BillTest.Store.index (BillTest.Store.lanes.site a) (D.data place)

/-- The columns that only one site has: the numbers `z` of its chain, both slacks and the kept rows, each present. -/
structure Columns where
  z : ℕ → ℤ
  exact : Rule.Book
  masked : Rule.Book
  kept : Rule.Book
  exact_ok : exact.ok index.size = true
  masked_ok : masked.ok index.size = true
  kept_ok : kept.ok (5*14743) = true

/-- **The record of site `a` from its columns.** The remaining data use shared stores and fixed constants. -/
def recordOf (a : Fin 80) (c : Columns) : Record where
  chain := ⟨chainAt a.val,11125177934813463,c.z⟩
  exact := c.exact
  masked := c.masked
  kept := c.kept
  power := 49
  point i := SourceMarks.entry (SourceMarks.Full.point a) i.val
  expo i := SourceMarks.entry (SourceMarks.Full.expo a) i.val
  discount i := ((BillTest.Store.lanes.site a).discount i.val).getD 0
  bills := (BillTest.Store.lanes.site a).table BillTest.Store.index
  exact_ok := c.exact_ok
  masked_ok := c.masked_ok
  kept_ok := c.kept_ok

/-- The discounts of the sources and those of the bills are read from one store. -/
theorem site_discount (a : Fin 80) (q : ℕ) : (BillTest.Store.lanes.site a).discount q =
    (SiteWords.Real.fees.get q).map fun z ↦ PackedSite.Form.read a (SiteWords.low z) := by
  rw [BillTest.Store.lanes,BillTest.site_fee,SiteWords.Bank.find_eq]
/-- For any columns, `recordOf a` reads the chain parameters, source data and bills specified by `Reads a`. -/
theorem recordOf_reads (a : Fin 80) (c : Columns) : Reads a (recordOf a c) where
  first := rfl
  second := rfl
  sources :=
    { power := rfl
      point := fun _ ↦ rfl
      expo := fun _ ↦ rfl
      discount := fun i v h ↦ by
        change ((BillTest.Store.lanes.site a).discount i.val).getD 0 = v
        rw [site_discount,h,Option.getD_some] }
  bills := fill_holds ((recordOf a c).data place) _ _

/-- **One family of site data.** The record is the site that the stored sources and bills fill in, over the
columns of the record itself. -/
theorem recordOf_siteOf (c : Fin 80 → Columns) (a : Fin 80) : (recordOf a (c a)).data place =
    BillTest.Store.siteOf (fun a ↦ SourceMarks.drawn ((recordOf a (c a)).data place) 49 a SiteWords.Real.fees.get
      (SourceMarks.Full.point a) (SourceMarks.Full.expo a)) (fun a ↦ (c a).z) a := rfl

/-- **The tests of one site.** Start and floor tests use the chain and stored words. Only the walk uses `T`. -/
structure SiteTests (T : RunTable) (D : Record) : Prop where
  start : StartLaw D.chain D.kept.value
  floors : ∀ i, 0 < i → i < 60000 → D.floorOk ratePos i = true
  walks : ∀ mode : Bool, tree.walk commonRates ((D.data place).floors commonRates) D.chain
    ((D.data place).charges widths picks T) mode (none,[]) = true

/-! ## From the tests by places

The walk adds the bills to the kept sums. They have to be the bills that the record holds, and this is proved here from
the stored words. No second table of bills is trusted. -/

section Places
variable {a : Fin 80} {D : Record}

/-- **The charges by places are those of the record.** At the place of a row the walk adds the lower number of its
bill word at this site, and at each other place it adds nothing. -/
theorem dues_of_rows (h : Reads a D) (R : RunSupply) {keep own : ℕ → ℕ}
    (kept : ∀ i < 60000, (keep i : ℤ) = R.keep (widths (label i)))
    (row : ∀ i < 60000, ∀ j < 59649, Rule.Real.key i = (Ticks.Full.table.cell j).key →
      ∃ z, BillTest.Store.bills.find j = some z ∧ own i = keep i+SiteWords.lower a.val z)
    (none : ∀ i < 60000, (∀ j < 59649, (Ticks.Full.table.cell j).key ≠ Rule.Real.key i) → own i = keep i) :
    Rule.Dues label 60000 widths picks.paid (runs R.keep) (D.data place).bills (fun i ↦ (keep i : ℤ))
      fun i ↦ (own i : ℤ)-keep i where
  keep := kept
  due i hi := by
    have law := BillTest.Store.copy_law table_law Rule.Real.same_cell
    by_cases e : ∃ j < 59649, Rule.Real.key i = (Ticks.Full.table.cell j).key
    · obtain ⟨j,hj,e⟩ := e
      obtain ⟨name,live⟩ := Rule.Real.paid_row hi hj e
      obtain ⟨z,hz,o⟩ := row i hi j hj e
      obtain ⟨w,hw,low,_⟩ := BillTest.Store.walk_reads law h.bills hj
      obtain rfl := Option.some.inj (hz.symm.trans hw)
      rw [live,Bool.cond_true,name,Rule.Real.same_cell j hj,low,o,Nat.cast_add,add_sub_cancel_left]
    have no : ∀ j < 59649, (Ticks.Full.table.cell j).key ≠ Rule.Real.key i := fun j hj x ↦ e ⟨j,hj,x.symm⟩
    rw [Rule.Real.unpaid hi no,Bool.cond_false,none i hi no,sub_self]

/-- **The tests of one site from its tests by places**, in natural numbers and with free cuts. -/
theorem tests_of_places (h : Reads a D) (R : RunSupply) (start : StartLaw D.chain D.kept.value)
    (floors : ∀ i, 0 < i → i < 60000 → D.floorOk ratePos i = true) {keep own : ℕ → ℕ}
    (kept : ∀ i < 60000, (keep i : ℤ) = R.keep (widths (label i)))
    (row : ∀ i < 60000, ∀ j < 59649, Rule.Real.key i = (Ticks.Full.table.cell j).key →
      ∃ z, BillTest.Store.bills.find j = some z ∧ own i = keep i+SiteWords.lower a.val z)
    (none : ∀ i < 60000, (∀ j < 59649, (Ticks.Full.table.cell j).key ≠ Rule.Real.key i) → own i = keep i)
    (cut : ℕ → Bool) {entry : Bool → ℕ → Rule.NatState}
    (first : ∀ mode, (Rule.Real.trunk cut 18 0).walkN (D.natTable ratePos Rule.Real.upperPos keep own
      (Rule.Real.capPos 0) 18) mode (entry mode) (Option.none,[]) = true)
    (rest : ∀ mode, ∀ i ∈ (Rule.Real.trunk cut 18 0).cuts, (Rule.Real.branch i).walkN
      (D.natTable ratePos Rule.Real.upperPos keep own (Rule.Real.capPos 0) 18) mode (entry mode) (entry mode i) = true) :
    SiteTests (runs R.keep) D where
  start := start
  floors := floors
  walks mode := Rule.Real.site_walk D start floors (fun _ ↦ add_sub_cancel _ _) (dues_of_rows h R kept row none) cut
    (first mode) (rest mode)

end Places

/-! ## The record of all sites -/

/-- **The finite record at the real tables**, for eighty records that read the tables of their own sites. Its second
part certifies stored words for both slacks, each required kept row and the empty row at each menu label. -/
def lowerTop (paid : PaidRows) (R : RunSupply) (D : Fin 80 → Record) (reads : ∀ a, Reads a (D a))
    (tests : ∀ a, SiteTests (runs R.keep) (D a)) :
    {_F : Finite80 packet assignment (xAt sheet seed) (yAt sheet seed) root8 //
      ∀ a, ∀ f ∈ menu.labels, (D a).Stored place f} :=
  have floors a := Rule.Real.site_floors (D a) (tests a).start (tests a).floors
  have same := Rule.Real.same_cell
  ⟨finite80_of_parts packet whole paid SourceLink.ps_length.le SourceMarks.Full.inside root_ok real_factors sheet seed
      seed_facts.1 seed_facts.2.1 (listed_menu listed) live Rule.Real.menu_codes found R.grid R.box R.boxes R.paths R.low
      R.nn Rule.Real.tree_grows Rule.Real.tree_cover (fun a ↦ (D a).data place)
      (fun a ↦ (tests a).start) (fun a ↦ Int.natCast_nonneg _) (fun a ↦ (floors a).1) (fun a ↦ (floors a).2.1)
      (fun a ↦ (floors a).2.2) (SourceMarks.Full.pay fun a ↦ (reads a).sources)
      (BillTest.Store.bills_of table_law same (fun a ↦ (reads a).bills) (fun a ↦ (reads a).first)
        (fun a ↦ (reads a).second) (BillTest.Store.store_agrees (BillTest.Store.copy_law table_law same) R.keep) R.root
        R.picked)
      fun a ↦ (tests a).walks,
    fun a f hf ↦ (D a).stored Rule.Real.index_law (by decide) (fun _ hi ↦ Rule.Real.label_found hi)
      (Rule.Real.mem_menu.mp hf)⟩

/-- **The same from the columns of the sites.** No agreement between tables is left to show. -/
def lowerTop_of_columns (paid : PaidRows) (R : RunSupply) (c : Fin 80 → Columns)
    (tests : ∀ a, SiteTests (runs R.keep) (recordOf a (c a))) :
    {_F : Finite80 packet assignment (xAt sheet seed) (yAt sheet seed) root8 //
      ∀ a, ∀ f ∈ menu.labels, (recordOf a (c a)).Stored place f} :=
  lowerTop paid R (fun a ↦ recordOf a (c a)) (fun a ↦ recordOf_reads a (c a)) tests

open Eight Eight.Trajectory in
/-- **Inputs of the conditional lower bound.** `slope` is the positivity supplied by the slope pages at the common
rates. It speaks of the packet of the finite record. -/
theorem bound_of_inputs (paid : PaidRows) (R : RunSupply) (c : Fin 80 → Columns)
    (tests : ∀ a, SiteTests (runs R.keep) (recordOf a (c a)))
    (slope : 0 < endpointSlope packet.law (beta8 packet.law actual.point.2.1)
      actual.point.1 actual.point.2.1 actual.point.2.2 actual.slope) :
    (11000001/1000000 : ℝ) ≤ stanleyWilf1324 :=
  (lowerTop_of_columns paid R c tests).1.bound_of_slope slope

end
end Domino.Motif.Bind.LowerTop
