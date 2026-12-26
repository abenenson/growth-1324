module

public import Growth1324.Lower.Finite.Bills.EightySites
public import Tests.Lower.Bills.OneSite

/-! # Controls for the bill test at eighty sites

The sheet of `Tests.Lower.Bills.OneSite` at eighty sites of four classes, `a % 4`. Every row is tested
for tighter bills at sites 0, 41 and 79. Row 4 is negative in three classes and positive in the last, so both words of one
place are used, and row 4 is read again by five longer labels. Discounts are larger than a word field, so they
are read from two words. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Assembly.BillControls
open Finset Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump Rule BillTest PackedSite
noncomputable section

/-! ## Words -/

def wordOf (f : ℕ → ℕ) : ℕ := (List.range 80).foldr (fun a x ↦ f a+radix*x) 0

/-- A signed column as two words. -/
def signed (f : ℕ → ℤ) : Signed := ⟨.word (wordOf fun a ↦ (f a).toNat),.word (wordOf fun a ↦ (-f a).toNat)⟩

/-- A column with fields of up to 104 bits. -/
def twice (f : ℕ → ℕ) : Form :=
  .plus (.word (wordOf fun a ↦ f a%2^52)) (.times (.word (wordOf fun a ↦ f a/2^52)) (2^52))

/-! ## Four classes of sites -/

/-- The discounts of class 3 differ from the rule at source 4. -/
def fee (c q : ℕ) : ℕ := if c = 3 ∧ q = 4 then 16000000000000000 else (discounts.getD q 0).toNat+c*1000000007

def lowTable : List (List ℤ) := [lows,
  [3277521201663710,3424219382978730,3086858666356839,645165170717641,-767966263801485,2261219136457802,
    -1034684184471130,1514871903727190,-546209316977538,1041561909538127,-441823831788468,300797107273081],
  [3277521467163712,3424219656320667,3086858907593267,645165197590141,-767966284564005,2261219234157803,
    -1034684337529540,1514872050877191,-546209426312447,1041561983565215,-441823933194453,300797203327781],
  [3277521732663714,3424219929662604,3086859148829695,645165224462641,443010696442424,2261219331857803,
    -1230862765028399,1514872198027192,-673529235733860,959033061834142,-909706715753196,469433533553315]]

def highTable : List (List ℤ) := [highs,
  [3277521201699705,3424219383014724,3086858666432006,645165170800584,-767966263658413,2261219136493796,
    -1034684184282288,1514871903763185,-546209316712194,1041561909924601,-441823831377876,300797107937012],
  [3277521467199707,3424219656356662,3086858907668434,645165197673084,-767966284420932,2261219234193797,
    -1034684337340698,1514872050913186,-546209426047102,1041561983951689,-441823932783861,300797203991714],
  [3277521732699708,3424219929698599,3086859148904863,645165224545584,443010696585497,2261219331893798,
    -1230862764842766,1514872198063187,-673529235470914,959033062218028,-909706715344865,469433534216956]]

def seedTable : List (ℤ × ℤ) := [(3644320987615431,3644320987615432),(3644321337615434,3644321337615435),
  (3644321687615436,3644321687615437),(3644322037615439,3644322037615440)]

def value (l : List (List ℤ)) (j a : ℕ) : ℤ := (l.getD (a%4) []).getD j 0

/-- The lanes, with `x` added to the lower and `y` to the upper bill of the row `i` at the site `b`. Every other
number stays. -/
def lanesWith (i b : ℕ) (x y : ℤ) : BillLanes where
  discount q := bif Nat.blt q 12 then some (twice fun a ↦ fee (a%4) q) else none
  lo j := bif Nat.blt j 12 then
    some (signed fun a ↦ value lowTable j a+if j = i ∧ a = b then x else 0) else none
  hi j := bif Nat.blt j 12 then
    some (signed fun a ↦ value highTable j a+if j = i ∧ a = b then y else 0) else none
  seedLo := signed fun a ↦ (seedTable.getD (a%4) (0,0)).1
  seedHi := signed fun a ↦ (seedTable.getD (a%4) (0,0)).2

def lanes : BillLanes := lanesWith 0 0 0 0

/-! ## Accepted at every site -/

/-- The words hold the numbers of the first site, and the last lane is read. -/
theorem lanes_read : (∀ j ∈ range 12, (lanes.site 0).lo j = lows[j]? ∧ (lanes.site 0).hi j = highs[j]? ∧
      (lanes.site 0).discount j = discounts[j]?) ∧
    (lanes.site 78).lo 4 = some (-767966284564005) ∧ (lanes.site 79).lo 4 = some 443010696442424 ∧
    (lanes.site 79).discount 11 = some 12848114745028431 ∧ (lanes.site 79).lo 12 = none := by decide +kernel

theorem lanes0 : lanesOk lanes rows 7 0 = true := by decide +kernel
theorem lanes1 : lanesOk lanes rows 5 7 = true := by decide +kernel

/-- The scalar test agrees, in one site of each class. -/
theorem lanes_scalar : ∀ a ∈ ([0,1,2,3,79] : List (Fin 80)), billsOk (lanes.site a) rows 12 0 = true := by
  decide +kernel

def sites (a : Fin 80) : SiteData marks.length :=
  fill { bare with chain := ⟨19000000000000001+(lanes.site a).seedLo,19000000000000001,fun _ ↦ 0⟩ } index
    (lanes.site a)

/-- **The premise `bills` at all eighty sites**, from two packed pages. -/
theorem lanes_billed : ∀ a, BillLaw (picksOf sheet) none (budgetOf sheet seed)
    (fun t ↦ (sites a).discount (home (sourceOf sheet seed t))) runs (sites a).chain (sites a).bills :=
  sheet_laws sheet seed (fun a ↦ fill_holds _ index (lanes.site a)) (by decide +kernel)
    (fun a ↦ (sheet_range sheet seed found shared0 (fill_holds _ index _) (lanes_sound lanes0 a)).join
      (sheet_range sheet seed found shared1 (fill_holds _ index _) (lanes_sound lanes1 a)))
    (by decide +kernel)

/-! ## Refused -/

/-- One unit too much in one lane: the first, a middle one and the last, for every row and both bills. -/
theorem one_lane : ∀ b ∈ [0,41,79], ∀ j ∈ range 12,
    lanesOk (lanesWith j b 1 0) rows 1 j = false ∧ lanesOk (lanesWith j b 0 (-1)) rows 1 j = false := by
  decide +kernel

/-- The accepted twin: one unit in the other direction, for every row. -/
theorem slack_lane : ∀ j ∈ range 12,
    lanesOk (lanesWith j 41 (-1) 0) rows 1 j = true ∧ lanesOk (lanesWith j 41 0 1) rows 1 j = true := by
  decide +kernel

/-- Runs with their ends exchanged, at every row. -/
theorem lanes_ends : ∀ j ∈ range 12, lanesOk lanes (change j fun r ↦
    { r with cuts := r.cuts.map fun c ↦ { c with left := c.right, right := c.left } }) 1 j = false := by
  decide +kernel

/-- Missing entries: a row, a discount, a bill of the row and a bill of a beginning. -/
theorem lanes_absent : lanesOk lanes rows 1 12 = false ∧
    lanesOk { lanes with discount := fun q ↦ if q = 11 then none else lanes.discount q } rows 1 11 = false ∧
    (∀ i ∈ [2,11], lanesOk { lanes with lo := fun j ↦ if j = i then none else lanes.lo j } rows 1 11 = false ∧
      lanesOk { lanes with hi := fun j ↦ if j = i then none else lanes.hi j } rows 1 11 = false) := by
  decide +kernel

/-- A field that is too wide for its word is refused, and so is the budget of another row. -/
theorem lanes_wide :
    lanesOk { lanes with discount := fun q ↦ some (.word (wordOf fun a ↦ fee (a%4) q)) } rows 1 0 = false ∧
    (∀ j ∈ range 12, ∀ i ∈ [0,11], i ≠ j →
      lanesOk lanes (change j fun r ↦ { r with budget := budgetAt i }) 1 j = false) := by decide +kernel

end
end Domino.Motif.Bind.Assembly.BillControls
