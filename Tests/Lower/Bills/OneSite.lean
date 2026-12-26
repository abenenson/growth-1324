module

public import Growth1324.Lower.Finite.Bills.SheetBills
public import Tests.Lower.Check.AssembledRecord

/-! # Controls for the bill test

One synthetic site: twelve labels, twelve sources, exact integers. Four lower bills are negative, and each of
them is read again by a longer label. The beginning `003` of the label `0034` is not picked, and the label of
length 18 has picked and unpicked beginnings. Every bill is the tightest that the law allows.

The law is proved from two pages. The same law is then decided directly, by the search of the list. Every
refusal is a proved negation or compares a whole diagnostic. At the end the test supplies the premise `bills`
of `finite80_of_parts` for the synthetic record of the assembly. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Assembly.BillControls
open Finset Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump Rule BillTest
noncomputable section

/-! ## The sheet -/

def tower (n : ℕ) : Code := (List.range n).map (·+1)

/-- Code and budget of each source. The points are not used here. -/
def marks : List (Code × Mark) := [([],⟨3500000000000000,0,0⟩),([1],⟨3600000000000000,0,0⟩),
  ([0,2],⟨2914159265358979,0,0⟩),([1,0,3],⟨2100000000000007,0,0⟩),([1,2,3],⟨1900000000000013,0,0⟩),
  ([0,0,3,4],⟨2300000000000023,0,0⟩),(tower 4,⟨1700000000000029,0,0⟩),([0,0,0,0,5],⟨2700000000000031,0,0⟩),
  (tower 5,⟨1600000000000037,0,0⟩),(tower 6,⟨1500000000000041,0,0⟩),(tower 8,⟨1400000000000043,0,0⟩),
  (tower 18,⟨1300000000000047,0,0⟩)]

/-- A copy of the source `i` with no gap deleted. -/
def plain (p : Code) (i : ℕ) : Copy.Line := ⟨p,i,[],List.range (p.length+1),10^16⟩

/-- Row 1 deletes a gap, so its factor is not one. Row 2 reads the source `02` for the label `12`. -/
def lineList : List Copy.Line := [plain [1] 1,⟨[0,2],1,[1],[0,2],11267831542479283⟩,plain [1,2] 2,
  plain [1,0,3] 3,plain [1,2,3] 4,plain [0,0,3,4] 5,plain (tower 4) 6,plain [0,0,0,0,5] 7,plain (tower 5) 8,
  plain (tower 6) 9,plain (tower 8) 10,plain (tower 18) 11]

def sheet : Copy.Sheet (10^16) 11125177934813463 11267831542479283 (sourceCodes marks) where
  rows := lineList
  good := by decide +kernel
  labels := by decide +kernel

abbrev seed : Fin (sourceCodes marks).length := ⟨0,by decide⟩

/-- The skipped label `003` has a large run and a small sum. -/
def runs : RunTable where
  left p k := if p = [0,0,3] then 30000000000000000 else 270000000000000*(((rawKey p+7*k)%23 : ℕ) : ℤ)+1234567
  right p k := if p = [0,0,3] then 30000000000098765 else 270000000000000*(((rawKey p+7*k)%23 : ℕ) : ℤ)+1333332
  keep p := if p = [0,0,3] then 5 else 9000000000000000+((rawKey p%1009 : ℕ) : ℤ)

/-! ## The stored tables -/

def keys : List ℕ := [33,1026,1058,33795,33859,1048676,1083492,33554437,34671749,1109495974,1136123877608,
  1279161767960855996852060722]

def index : PickTable ℕ := ⟨12,4,fun i ↦ keys.getD i 0,id⟩

/-- Budget, source, sum and cuts of each row. A cut is its length, its place, and both ends of its run. -/
def stored : List BillRow := [
  ⟨3600000000000000,1,9000000000000033,[⟨0,0,2700000001234567,2700000001333332⟩]⟩,
  ⟨4056419355292541,1,9000000000000017,[⟨0,0,3780000001234567,3780000001333332⟩]⟩,
  ⟨2914159265358979,2,9000000000000049,[⟨0,0,1234567,1333332⟩,⟨1,0,1890000001234567,1890000001333332⟩]⟩,
  ⟨2100000000000007,3,9000000000000498,[⟨0,0,2160000001234567,2160000001333332⟩,
    ⟨1,0,4050000001234567,4050000001333332⟩]⟩,
  ⟨1900000000000013,4,9000000000000562,[⟨0,0,810000001234567,810000001333332⟩,
    ⟨1,0,2700000001234567,2700000001333332⟩,⟨2,2,4590000001234567,4590000001333332⟩]⟩,
  ⟨2300000000000023,5,9000000000000325,[⟨0,0,3780000001234567,3780000001333332⟩]⟩,
  ⟨1700000000000029,6,9000000000000835,[⟨0,0,2160000001234567,2160000001333332⟩,
    ⟨1,0,4050000001234567,4050000001333332⟩,⟨2,2,5940000001234567,5940000001333332⟩,
    ⟨3,4,1620000001234567,1620000001333332⟩]⟩,
  ⟨2700000000000031,7,9000000000000142,[⟨0,0,3510000001234567,3510000001333332⟩]⟩,
  ⟨1600000000000037,8,9000000000000491,[⟨0,0,2160000001234567,2160000001333332⟩,
    ⟨1,0,4050000001234567,4050000001333332⟩,⟨2,2,5940000001234567,5940000001333332⟩,
    ⟨3,4,1620000001234567,1620000001333332⟩,⟨4,6,3510000001234567,3510000001333332⟩]⟩,
  ⟨1500000000000041,9,9000000000000583,[⟨0,0,2430000001234567,2430000001333332⟩,
    ⟨1,0,4320000001234567,4320000001333332⟩,⟨2,2,1234567,1333332⟩,⟨3,4,1890000001234567,1890000001333332⟩,
    ⟨4,6,3780000001234567,3780000001333332⟩,⟨5,8,5670000001234567,5670000001333332⟩]⟩,
  ⟨1400000000000043,10,9000000000000905,[⟨0,0,4860000001234567,4860000001333332⟩,
    ⟨1,0,540000001234567,540000001333332⟩,⟨2,2,2430000001234567,2430000001333332⟩,
    ⟨3,4,4320000001234567,4320000001333332⟩,⟨4,6,1234567,1333332⟩,⟨5,8,1890000001234567,1890000001333332⟩,
    ⟨6,9,3780000001234567,3780000001333332⟩]⟩,
  ⟨1300000000000047,11,9000000000000484,[⟨0,0,2430000001234567,2430000001333332⟩,
    ⟨1,0,4320000001234567,4320000001333332⟩,⟨2,2,1234567,1333332⟩,⟨3,4,1890000001234567,1890000001333332⟩,
    ⟨4,6,3780000001234567,3780000001333332⟩,⟨5,8,5670000001234567,5670000001333332⟩,
    ⟨6,9,1350000001234567,1350000001333332⟩,⟨8,10,5130000001234567,5130000001333332⟩]⟩]

def rows (j : ℕ) : Option BillRow := stored[j]?

def lows : List ℤ := [3277520936163709,3424219109636793,3086858425120411,645165143845141,-767966243038965,
  2261219038757802,-1034684031412719,1514871756577189,-546209207642630,1041561835511040,-441823730382482,
  300797011218380]

def highs : List ℤ := [3277520936199703,3424219109672787,3086858425195578,645165143928083,-767966242895893,
  2261219038793796,-1034684031223878,1514871756613184,-546209207377286,1041561835897512,-441823729971891,
  300797011882310]

def discounts : List ℤ := [10412345678901234,11837465564738291,12718281828459045,13141592653589793,
  9626433832795028,15820749445923078,16406286208998628,10348253421170679,18214808651328230,16647093844609550,
  15822317253594081,12848111745028410]

def cols : BillColumns where
  discount i := discounts[i]?
  lo i := lows[i]?
  hi i := highs[i]?
  seedLo := 3644320987615431
  seedHi := 3644320987615432

def line (j : ℕ) : Option Copy.Line := lineList[j]?

/-- Source budgets, read without the price menu. -/
def money (i : ℕ) : Option ℕ := [3500000000000000,3600000000000000,2914159265358979,2100000000000007,
  1900000000000013,2300000000000023,1700000000000029,2700000000000031,1600000000000037,1500000000000041,
  1400000000000043,1300000000000047][i]?

/-- The largest chain that the start conditions allow. -/
def chain : ChainTable := ⟨22644320987615432,19000000000000001,fun _ ↦ 0⟩

def bare : SiteData marks.length := ⟨chain,fun _ _ ↦ 0,fun _ ↦ 0,fun _ ↦ none,0,fun _ ↦ 0,fun _ ↦ 0,fun _ ↦ 0,
  ⟨fun _ ↦ 0,fun _ ↦ 0⟩⟩

abbrev site : SiteData marks.length := fill bare index cols

/-! ## The accepted site -/

theorem found : index.pickOk (numbered sheet) = true := by decide +kernel
theorem lines : Reads line 0 sheet.rows := .of_test (by decide +kernel)
theorem budgets : Reads money 0 (marks.map fun x ↦ x.2.budget) := .of_test (by decide +kernel)

/-- The shared test of the rows `a, …, a+n-1`. -/
abbrev sharedOk (r : ℕ → Option BillRow) (a n : ℕ) : Bool :=
  cutsOk index runs (pickAt line money (10^16)) r n a

theorem shared0 : CutRange index (picksOf sheet) runs (budgetOf sheet seed) (placeOf sheet seed) rows 0 7 :=
  sheet_cuts sheet seed found lines budgets (by decide +kernel)
theorem shared1 : CutRange index (picksOf sheet) runs (budgetOf sheet seed) (placeOf sheet seed) rows 7 5 :=
  sheet_cuts sheet seed found lines budgets (by decide +kernel)

theorem page0 : SheetRange sheet seed runs site 0 7 :=
  sheet_range sheet seed found shared0 (fill_holds bare index cols) (by decide +kernel)
theorem page1 : SheetRange sheet seed runs site 7 5 :=
  sheet_range sheet seed found shared1 (fill_holds bare index cols) (by decide +kernel)

theorem started :
    startOk cols chain (budgetOf sheet seed none) (runs.keep []) (placeOf sheet seed none) = true := by
  decide +kernel

abbrev Law (D : BillTable) : Prop := BillLaw (picksOf sheet) none (budgetOf sheet seed)
  (fun c ↦ site.discount (home (sourceOf sheet seed c))) runs chain D

/-- **The law of the site**, from two pages. -/
theorem billed : Law site.bills :=
  sheet_law sheet seed (fill_holds bare index cols) started (page0.join page1) (by decide +kernel)

/-- The same statement by its own definition, with the search of the list. -/
theorem billed_direct : Law site.bills := by decide +kernel

/-- What the introduction promises: signs, the unpicked beginnings, and the lengths. -/
theorem shapes : (lows.map fun x ↦ decide (x < 0)) =
      [false,false,false,false,true,false,true,false,true,false,true,false] ∧
    pickOf (picksOf sheet) [0,0,3] = none ∧ pickOf (picksOf sheet) (tower 7) = none ∧
    stored.map (fun r ↦ r.cuts.length) = [1,1,2,2,3,1,4,1,5,6,7,8] ∧ (tower 18).length = 18 := by
  decide +kernel

/-- Two stored bills in the table the plans read, the low at `tower 4` and the high at `[]`. -/
theorem table_reads : site.bills.lo (tower 4) = -1034684031412719 ∧ site.bills.hi [] = 3644320987615432 := by
  decide +kernel

/-- A page may use a part of a shared range. -/
example : SheetRange sheet seed runs site 2 3 :=
  sheet_range sheet seed found (shared0.part (by decide) (by decide)) (fill_holds bare index cols)
    (by decide +kernel)

/-- A list that is written by a rule is read without a pass. -/
example (f : ℕ → Copy.Line) : Reads (fun j ↦ bif Nat.blt j 60000 then some (f j) else none) 0
    ((List.range 60000).map f) := .of_range f 60000

/-! ## Refused by the shared test -/

/-- One stored row changed. -/
def change (j : ℕ) (f : BillRow → BillRow) (i : ℕ) : Option BillRow :=
  bif Nat.beq i j then (rows i).map f else rows i

def cutCount (j : ℕ) : ℕ := (stored[j]?.map fun r ↦ r.cuts.length).getD 0
def budgetAt (j : ℕ) : ℤ := (stored[j]?.map BillRow.budget).getD 0

/-- The helper changes nothing by itself. -/
theorem unchanged : ∀ j ∈ range 12, sharedOk (change j id) 0 12 = true ∧
    billsOk cols (change j id) 12 0 = true := by decide +kernel

/-- Any one of the 41 cuts left out. -/
theorem dropped_cut : ∀ j ∈ range 12, ∀ i ∈ range (cutCount j),
    sharedOk (change j fun r ↦ { r with cuts := r.cuts.eraseIdx i }) j 1 = false := by decide +kernel

/-- The cut at the empty beginning left out. -/
theorem no_empty_beginning : ∀ j ∈ range 12,
    sharedOk (change j fun r ↦ { r with cuts := r.cuts.tail }) j 1 = false := by decide +kernel

/-- A cut at the unpicked beginning `003`, with the right ends and places 0 through 12. -/
theorem extra_cut : ∀ i ∈ range 13, sharedOk (change 5 fun r ↦
    { r with cuts := r.cuts++[⟨3,i,runs.left [0,0,3,4] 3,runs.right [0,0,3,4] 3⟩] }) 5 1 = false := by
  decide +kernel

/-- The same inside the label of length 18, at the unpicked beginning of length 7. -/
theorem extra_cut_long : ∀ i ∈ range 13, sharedOk (change 11 fun r ↦
    { r with cuts := r.cuts.insertIdx 7 ⟨7,i,runs.left (tower 18) 7,runs.right (tower 18) 7⟩ }) 11 1 =
      false := by
  decide +kernel

/-- A picked beginning with the place of another label. -/
theorem wrong_place : ∀ j ∈ [4,6,8,9,10,11], ∀ i ∈ range 13, i ≠ 2 → sharedOk (change j fun r ↦
    { r with cuts := r.cuts.map fun c ↦ if c.k = 2 then { c with place := i } else c }) j 1 = false := by
  decide +kernel

/-- The shared test refuses exchanged ends at every row and every cut. -/
theorem exchanged_ends : ∀ j ∈ range 12, ∀ i ∈ range (cutCount j),
    sharedOk (change j fun r ↦
      { r with cuts := r.cuts.modify i fun c ↦ { c with left := c.right, right := c.left } }) j 1 = false := by
  decide +kernel

/-- The budget or the source of another row, and a sum that is one unit off. -/
theorem other_row : ∀ j ∈ range 12,
    (∀ i ∈ range 12, i ≠ j → sharedOk (change j fun r ↦ { r with budget := budgetAt i }) j 1 = false) ∧
    (∀ i ∈ range 12, (rows j).map BillRow.source ≠ some i →
      sharedOk (change j fun r ↦ { r with source := i }) j 1 = false) ∧
    sharedOk (change j fun r ↦ { r with keep := r.keep+1 }) j 1 = false := by decide +kernel

/-- A missing row, and a range that goes past the last pick. -/
theorem absent_row : (∀ j ∈ range 12, sharedOk (fun i ↦ if i = j then none else rows i) 0 12 = false) ∧
    sharedOk (fun i ↦ rows (min i 11)) 0 13 = false := by decide +kernel

/-- `(0,34)` and `(1,2)` have one key, and that key is picked. The digit guard refuses the cut, whether it is
listed or not. The label `(1,2,3)` with the same place is accepted. -/
theorem alias_refused : rawKey [0,34] = rawKey [1,2] ∧ index.hits (rawKey [0,34]) = true ∧
    index.find [0,34] = none ∧
    (∀ l ∈ [[0],[0,2]], walk index runs [0,34,3] 0 1 [0,34,3]
      (l.map fun k ↦ ⟨k,2,runs.left [0,34,3] k,runs.right [0,34,3] k⟩) = false) ∧
    walk index runs [1,2,3] 0 1 [1,2,3] ([(0,0),(1,0),(2,2)].map fun x ↦
      ⟨x.1,x.2,runs.left [1,2,3] x.1,runs.right [1,2,3] x.1⟩) = true := by decide +kernel

/-! ## Refused by the test of the site -/

def bump (l : List ℤ) (j : ℕ) (d : ℤ) (i : ℕ) : Option ℤ := l[i]?.map fun x ↦ bif Nat.beq i j then x+d else x
def put (l : List ℤ) (j : ℕ) (v : ℤ) (i : ℕ) : Option ℤ := l[i]?.map fun x ↦ bif Nat.beq i j then v else x
def without (l : List ℤ) (j i : ℕ) : Option ℤ := bif Nat.beq i j then none else l[i]?

/-- Every lower bill is tight, and so is every upper bill. The law itself is false for the same tables. -/
theorem one_unit : ∀ j ∈ range 12,
    billsOk { cols with lo := bump lows j 1 } rows 1 j = false ∧
    billsOk { cols with hi := bump highs j (-1) } rows 1 j = false ∧
    ¬Law (BillColumns.table { cols with lo := bump lows j 1 } index) ∧
    ¬Law (BillColumns.table { cols with hi := bump highs j (-1) } index) := by decide +kernel

/-- Bills made with `left` and `right` exchanged at the negative bills. -/
theorem sign_rule : ∀ x ∈ ([(6,-1034684031405135,-1034684031231463),(8,-546209207624826,-546209207395090),
      (9,1041561835534238,1041561835874314),(10,-441823730359283,-441823729995089),
      (11,300797011245942,300797011854748)] : List (ℕ × ℤ × ℤ)),
    billsOk { cols with lo := put lows x.1 x.2.1 } rows 1 x.1 = false ∧
    billsOk { cols with hi := put highs x.1 x.2.2 } rows 1 x.1 = false := by decide +kernel

/-- Upper bills made with `hi` in the lower sum. -/
theorem hi_for_lo : ∀ x ∈ ([(2,3086858425188775),(3,645165143913505),(4,-767966242940113),
      (6,-1034684031306283),(7,1514871756613183),(8,-546209207525974),(9,1041561835633090),
      (10,-441823730250144),(11,300797011355081)] : List (ℕ × ℤ)),
    billsOk { cols with hi := put highs x.1 x.2 } rows 1 x.1 = false := by decide +kernel

/-- The whole column `hi` in the place of `lo`. -/
theorem hi_column : ∀ j ∈ range 12, billsOk { cols with lo := cols.hi } rows 1 j = false := by decide +kernel

/-- The budget of another row, if a wrong shared row were used. -/
theorem other_budget : ∀ j ∈ range 12, ∀ i ∈ range 12, i ≠ j →
    billsOk cols (change j fun r ↦ { r with budget := budgetAt i }) 1 j = false := by decide +kernel

/-- A missing bill of the row, a missing bill of a beginning, a missing discount and a missing row. -/
theorem absent : (∀ j ∈ range 12,
      billsOk { cols with lo := without lows j } rows 1 j = false ∧
      billsOk { cols with hi := without highs j } rows 1 j = false ∧
      billsOk cols (fun i ↦ if i = j then none else rows i) 1 j = false) ∧
    (∀ i ∈ [0,2,4,6,8,9,10], billsOk { cols with lo := without lows i } rows 1 11 = false ∧
      billsOk { cols with hi := without highs i } rows 1 11 = false) ∧
    ∀ i ∈ range 12, i ≠ 0 → billsOk { cols with discount := without discounts i } rows 12 0 = false := by
  decide +kernel

/-- The columns with a thirteenth entry: the best bills of the skipped label `003`. -/
def longer : BillColumns := { cols with
  lo := fun i ↦ (lows++[-8173228505628424])[i]?
  hi := fun i ↦ (highs++[-8173228505592427])[i]? }

def skipped : BillRow := ⟨2100000000000007,3,5,[⟨0,0,30000000000000000,30000000000098765⟩]⟩

/-- The skipped label as a row passes the shared test, and its bills pass the first two inequalities. Only
`0 ≤ keep+lo` refuses it: with a larger sum the same row is accepted. -/
theorem skipped_label : skipped.agrees index runs [0,0,3] 2100000000000007 3 = true ∧
    skipped.paid longer 12 = false ∧
    BillRow.paid longer 12 { skipped with keep := 8173228505628424 } = true ∧
    BillRow.paid longer 12 { skipped with keep := 8173228505628423 } = false := by decide +kernel

/-- The table without the skipped label does not fit a list with it. -/
theorem skipped_table : index.find [0,0,3] = none ∧
    index.pickOk ((numbered sheet).insertIdx 3 ([0,0,3],3)) = false := by decide +kernel

/-- The start conditions: both seed bills, the chain, and the discount of the seed. -/
theorem start_refused :
    startOk { cols with seedHi := 3644320987615431 } chain 3500000000000000 9000000000000001 0 = false ∧
    startOk { cols with seedLo := 3644320987615432 } chain 3500000000000000 9000000000000001 0 = false ∧
    startOk cols { chain with a := 22644320987615433 } 3500000000000000 9000000000000001 0 = false ∧
    startOk cols { chain with b := 19000000000000002 } 3500000000000000 9000000000000001 0 = false ∧
    startOk { cols with discount := without discounts 0 } chain 3500000000000000 9000000000000001 0 = false ∧
    startOk cols chain 3500000000000000 9000000000000001 0 = true := by decide +kernel

/-- Readers with a wrong or a missing entry. -/
theorem reader_refused :
    Reads.test (fun j ↦ if j = 7 then lineList[8]? else lineList[j]?) 0 sheet.rows = false ∧
    Reads.test (fun j ↦ if j = 11 then none else lineList[j]?) 0 sheet.rows = false := by decide +kernel

/-! ## Refused: ranges that do not meet, and a missing last row -/

section Ranges
variable {D : SiteData marks.length}

example (u : SheetRange sheet seed runs D 0 7) (v : SheetRange sheet seed runs D 7 5) :
    SheetRange sheet seed runs D 0 12 := u.join v

set_option pp.mvars false

/-- error: Application type mismatch: The argument
  v
has type
  SheetRange sheet seed runs D 8 4
but is expected to have type
  BillRange (picksOf sheet) (budgetOf sheet seed) (fun c => D.discount (home (sourceOf sheet seed c))) runs D.bills
    (0 + 7) ?_
in the application
  BillRange.join u v -/
#guard_msgs in
example (u : SheetRange sheet seed runs D 0 7) (v : SheetRange sheet seed runs D 8 4) :
    SheetRange sheet seed runs D 0 12 := u.join v

/-- error: Application type mismatch: The argument
  v
has type
  SheetRange sheet seed runs D 6 6
but is expected to have type
  BillRange (picksOf sheet) (budgetOf sheet seed) (fun c => D.discount (home (sourceOf sheet seed c))) runs D.bills
    (0 + 7) ?_
in the application
  BillRange.join u v -/
#guard_msgs in
example (u : SheetRange sheet seed runs D 0 7) (v : SheetRange sheet seed runs D 6 6) :
    SheetRange sheet seed runs D 0 12 := u.join v

/-- error: Tactic `decide` proved that the proposition
  sheet.rows.length ≤ 11
is false -/
#guard_msgs in
example (all : SheetRange sheet seed runs site 0 11) : Law site.bills :=
  sheet_law sheet seed (fill_holds bare index cols) started all (by decide +kernel)

example (all : SheetRange sheet seed runs site 0 12) : Law site.bills :=
  sheet_law sheet seed (fill_holds bare index cols) started all (by decide +kernel)

end Ranges

/-! ## The premise of the assembled record -/

def toyRows (j : ℕ) : Option BillRow := [⟨3600000000000000,1,0,[⟨0,0,10^16,10^16⟩]⟩][j]?

def toyCols (a : Fin 80) : BillColumns where
  discount i := [Test.discountAt a,Test.discountAt a][i]?
  lo j := [Test.leafBill a][j]?
  hi j := [Test.leafBill a+2][j]?
  seedLo := Test.emptyBill a
  seedHi := Test.emptyBill a+1

theorem toy_holds (a : Fin 80) : Holds Test.table (toyCols a) (Test.data a) where
  bills :=
    { seedLo := rfl
      seedHi := rfl
      lo := fun p j v ne _ h ↦ by
        cases j with
        | zero => exact (ite_eq_right ne).trans (Option.some.inj h)
        | succ j => simp [toyCols] at h
      hi := fun p j v ne _ h ↦ by
        cases j with
        | zero => exact (ite_eq_right ne).trans (Option.some.inj h)
        | succ j => simp [toyCols] at h }
  discount i v h := by
    rcases i with ⟨_|_|i,hi⟩
    · exact Option.some.inj h
    · exact Option.some.inj h
    · simp [toyCols] at h

theorem toy_shared : CutRange Test.table (picksOf Test.sheet) Test.runs (budgetOf Test.sheet Test.seed)
    (placeOf Test.sheet Test.seed) toyRows 0 1 :=
  sheet_cuts Test.sheet Test.seed Test.found (line := fun j ↦ Test.sheet.rows[j]?)
    (money := fun i ↦ [3500000000000000,3600000000000000][i]?) (.of_test (by decide +kernel))
    (.of_test (by decide +kernel)) (by decide +kernel)

theorem toy_paid : ∀ a, billsOk (toyCols a) toyRows 1 0 = true := by decide +kernel

theorem toy_start : ∀ a, startOk (toyCols a) (Test.data a).chain (budgetOf Test.sheet Test.seed none)
    (Test.runs.keep []) (placeOf Test.sheet Test.seed none) = true := by decide +kernel

/-- **The assembled record with the bills of this test**, at all eighty sites. -/
def record : Finite80 Test.packet Test.assigned (xAt Test.sheet Test.seed) (yAt Test.sheet Test.seed) root8 :=
  finite80_of_parts Test.packet Test.whole Test.paid le_rfl (by decide +kernel) root_ok Test.factors
    Test.sheet Test.seed rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (codes := digits)
    (fun f _ ↦ (code_digits f).symm) (t := Test.table) Test.found Test.grid Test.box (shelf := Test.shelf)
    (T := Test.runs) (by decide +kernel) Test.paths Test.keep (by decide +kernel) (tree := Test.tree)
    (by decide +kernel) (by decide +kernel) Test.data (by decide +kernel) (by decide +kernel) Test.safe
    (by decide +kernel) (by decide +kernel) Test.payments
    (sheet_laws Test.sheet Test.seed toy_holds toy_start
      (fun a ↦ sheet_range Test.sheet Test.seed Test.found toy_shared (toy_holds a) (toy_paid a))
      (by decide +kernel))
    Test.walked

end
end Domino.Motif.Bind.Assembly.BillControls
