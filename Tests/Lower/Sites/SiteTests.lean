module

public import Growth1324.Lower.Finite.Sites.SiteTests
public import Tests.Lower.Sites.EightySites

/-! # Controls for the tests of one site in natural numbers

The 24 labels of `Tests.Lower.Sites.SiteRecord` and the eighty sites of `Tests.Lower.Sites.EightySites`. The floor tests
run over places, the walks in natural numbers, and each accepted result is carried to the premises as they stand. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.SiteTest
open Finset Forest Checker Checker.Direct Checker.Direct.Cuts
open Test hiding label names site floors index

/-! ## Floors -/

abbrev rateN (b : Bool) (i d : ℕ) : ℕ := (rates.rate b (label i) d).toNat

theorem rateN_eq (b : Bool) (i : ℕ) (hi : i < index.size) (d : ℕ) (hd : d ≤ 4) :
    (rateN b i d : ℤ) = rates.rate b (label i) d :=
  (by decide +kernel : ∀ b : Bool, ∀ i ∈ range 24, ∀ d ∈ range 5, (rateN b i d : ℤ) = rates.rate b (label i) d) b i
    (Finset.mem_range.mpr hi) d (Finset.mem_range.mpr (by omega))

/-- The 23 nonempty places in two ranges. -/
theorem laws : rangeOk (site.floorOk rateN) (11+12) 1 = true :=
  rangeOk_trans (by decide +kernel) (by decide +kernel)

theorem tests (i : ℕ) (low : 0 < i) (high : i < index.size) : site.floorOk rateN i = true :=
  rangeOk_at laws low (by change _ < 24 at high; omega)

theorem every : ∀ f ∈ demo.labels, ∃ i < index.size, label i = f := by decide +kernel
theorem start : StartLaw site.chain site.kept.value := by decide +kernel

/-- The three premises at the forests, from the two ranges. -/
theorem premises : (∀ f ∈ demo.labels, f ≠ .nil → ∀ mode : Bool, ∀ d ∈ range 5, 0 ≤ floors.slack mode f d) ∧
    (∀ f ∈ demo.labels, rowOk floors (site.data place).kept f = true) ∧
    ∀ f ∈ demo.labels, fallOk floors f = true :=
  site.floors_ok index_law suffixes found every rateN_eq start tests

/-- The site with another column of kept rows. A column that is not stored gives the site itself. -/
def other (l : List ℕ) : SiteRecord index 18 0 :=
  if h : (book l).ok 90 = true then {site with kept := book l, kept_ok := h} else site

/-- The premises as they stand, evaluated at all 24 forests. -/
def slowOk (D : SiteRecord index 18 0) : Bool := (.nil::listed).all fun f ↦
  (decide (f = .nil) || [false,true].all fun b ↦ (List.range 5).all fun d ↦
    decide (0 ≤ ((D.data place).floors rates).slack b f d)) &&
  rowOk ((D.data place).floors rates) (D.data place).kept f && fallOk ((D.data place).floors rates) f

def fastOk (D : SiteRecord index 18 0) : Bool := rangeOk (D.floorOk rateN) 23 1

/-- One word changed, by one unit up, by 10^16 up or by one unit down. The test by places gives the same answer as
the premises at the forests, for six words from different rows. -/
theorem same_answer : ∀ j ∈ [0,7,23,47,61,89],
    ∀ c ∈ [keptWords.modify j (·+1),keptWords.modify j (·+10^16),keptWords.modify j (·-1)],
    fastOk (other c) = slowOk (other c) := by decide +kernel

/-- Each of the 90 words matters: 10^16 more in any one of them is refused. The changed column is stored, so the
refusal comes from the laws. -/
theorem raised_refused : ∀ j < 90, (book (keptWords.modify j (·+10^16))).ok 90 = true ∧
    fastOk (other (keptWords.modify j (·+10^16))) = false := by decide +kernel

/-! ## Walks -/

def upperN (i d : ℕ) : ℕ := (rates.upper (label i) d).toNat
def capN (d : ℕ) : ℕ := (rates.cap .nil d).toNat
def keepN (i : ℕ) : ℕ := (keepAt i).toNat
/-- The sum of `keep` and of the bill. It is positive also where the bill is negative. -/
def ownN (i : ℕ) : ℕ := (keepAt i+dues.getD i 0).toNat

abbrev nat (D : SiteRecord index 18 0) (own : ℕ → ℕ) : NatTable := D.natTable rateN upperN keepN own capN 13

def pairs (l : List (ℤ × ℤ)) : Pairs := l.map fun e ↦ (e.1.toNat,e.2.toNat)
def entryN (mode : Bool) (i : ℕ) : NatState := ((entry mode i).1,pairs (entry mode i).2)

theorem dues_nat : Dues label index.size wide Test.index.paid runs bills (fun i ↦ (keepN i : ℤ))
    fun i ↦ (ownN i : ℤ)-keepN i where
  keep i hi := (by decide +kernel : ∀ i ∈ range 24, (keepN i : ℤ) = runs.keep (wide (label i))) i
    (Finset.mem_range.mpr hi)
  due i hi := (by decide +kernel : ∀ i ∈ range 24, (ownN i : ℤ)-keepN i =
    bif Test.index.paid (wide (label i)) then bills.lo (wide (label i)) else 0) i (Finset.mem_range.mpr hi)

theorem top_nat : ∀ mode : Bool, top.walkN (nat site ownN) mode (entryN mode) (none,[]) = true := by decide +kernel
theorem parts_nat : ∀ mode : Bool, ∀ i ∈ top.cuts,
    (part i).walkN (nat site ownN) mode (entryN mode) (entryN mode i) = true := by decide +kernel

abbrev intTable : PlaceTable := site.table (fun b i d ↦ (rateN b i d : ℤ)) (fun i d ↦ (upperN i d : ℤ))
  (fun i ↦ (keepN i : ℤ)) (fun i ↦ (ownN i : ℤ)-keepN i) 13

theorem uppers_eq (i : ℕ) (hi : i < index.size) (d : ℕ) (hd : d ≤ 4) : (upperN i d : ℤ) = rates.upper (label i) d :=
  (by decide +kernel : ∀ i ∈ range 24, ∀ d ∈ range 5, (upperN i d : ℤ) = rates.upper (label i) d) i
    (Finset.mem_range.mpr hi) d (Finset.mem_range.mpr (by omega))

/-- The same walks over integers, as the finite record asks for them. -/
theorem walks_nat (mode : Bool) : top.walk rates ((site.data place).floors rates) site.chain intTable mode
      (fun i ↦ (entryN mode i).int) (none,[]) = true ∧
    ∀ i ∈ top.cuts, (part i).walk rates ((site.data place).floors rates) site.chain intTable mode
      (fun i ↦ (entryN mode i).int) (entryN mode i).int = true := site.walks_ok (m := 13) (place := place) (label := label) (R := rates) index_law suffixes
  found rateN_eq (upper := upperN) uppers_eq
  start tests (cap := capN) (fun d hd ↦ (by decide +kernel : ∀ d ∈ range 5, rates.cap .nil d = capN d) d
    (Finset.mem_range.mpr (by omega))) (fun _ ↦ by omega) dues_nat inside.1 inside.2 (top_nat mode) (parts_nat mode)

/-- They give the whole walk of `Tests.Lower.Walks.Rules` again, with `chargesOf` and over the forests. -/
theorem whole_nat (mode : Bool) : (Plot.tree label top part).walk rates ((site.data place).floors rates) site.chain
    ((site.data place).charges wide Test.index runs) mode (none,[]) = true :=
  Plot.walk_tree suffixes (site.table_agrees suffixes found rateN_eq uppers_eq dues_nat) inside.1 inside.2
    (walks_nat mode).1 (walks_nat mode).2

def swapN (e : ℕ → NatState) (i : ℕ) (x : NatState) : ℕ → NatState := fun j ↦ if j = i then x else e j

/-- Refused: a height one unit up or down, a ceiling one unit up, another depth, another trigger, another flag, a
missing position, the entry of another cut and that of the other mode. -/
theorem entries_nat : ∀ mode : Bool, ∀ x ∈ ([
      (0,(some (.seen false 1 0),[(13965728658110000,(entryN mode 0).2.head!.2+1)]++(entryN mode 0).2.tail)),
      (0,(some (.seen false 1 0),[(13965728658110000,(entryN mode 0).2.head!.2-1)]++(entryN mode 0).2.tail)),
      (0,(some (.seen false 1 0),[(13965728658110001,(entryN mode 0).2.head!.2)]++(entryN mode 0).2.tail)),
      (0,(some (.seen false 1 1),(entryN mode 0).2)),(0,(some (.seen false 2 0),(entryN mode 0).2)),
      (0,(some (.seen true 1 0),(entryN mode 0).2)),(0,((entryN mode 0).1,(entryN mode 0).2.tail)),
      (0,entryN mode 1),(1,entryN mode 0),(2,entryN mode 1),(1,entryN (!mode) 1)] : List (ℕ × NatState)),
    top.walkN (nat site ownN) mode (swapN (entryN mode) x.1 x.2) (none,[]) = false := by decide +kernel

/-- Refused: one unit more in one slack, at three labels in different parts, and the two modes exchanged. -/
theorem slack_nat :
    top.walkN (nat (moved (book (upAt 1)) site.masked (by decide +kernel)) ownN) false (entryN false) (none,[]) = false ∧
    (part 0).walkN (nat (moved (book (upAt 18)) site.masked (by decide +kernel)) ownN) false (entryN false)
      (entryN false 0) = false ∧
    (part 1).walkN (nat (moved (book (upAt 17)) site.masked (by decide +kernel)) ownN) false (entryN false)
      (entryN false 1) = false ∧
    top.walkN (nat (moved site.masked site.exact (by decide +kernel)) ownN) true (entryN true) (none,[]) = false := by
  decide +kernel

end Domino.Motif.Bind.Rule.SiteTest

namespace Domino.Motif.Bind.Assembly.RouteTest
open Finset Forest Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
open Checker.Direct.Chart (legal_of)
open Rule (NatState Dues)
open Test
noncomputable section

abbrev rateN (b : Bool) (i d : ℕ) : ℕ := (rate b i d).toNat
abbrev upperN (i d : ℕ) : ℕ := (upper i d).toNat
abbrev capN (d : ℕ) : ℕ := (packet.rates.cap .nil d).toNat
abbrev keepN (i : ℕ) : ℕ := (keepAt i).toNat
abbrev ownN (a : Fin 80) (i : ℕ) : ℕ := (keepAt i+dueAt a i).toNat
def entryN (a : Fin 80) (mode : Bool) (i : ℕ) : NatState := ((entry a mode i).1,Rule.SiteTest.pairs (entry a mode i).2)

theorem rates_nat (b : Bool) (i : ℕ) (hi : i < index.size) (d : ℕ) (hd : d ≤ 4) :
    (rateN b i d : ℤ) = packet.rates.rate b (label i) d :=
  (by decide +kernel : ∀ b : Bool, ∀ i ∈ range 2, ∀ d ∈ range 5, (rateN b i d : ℤ) = packet.rates.rate b (label i) d) b i
    (mem_range.mpr hi) d (mem_range.mpr (by omega))

theorem uppers_nat (i : ℕ) (hi : i < index.size) (d : ℕ) (hd : d ≤ 4) :
    (upperN i d : ℤ) = packet.rates.upper (label i) d :=
  (by decide +kernel : ∀ i ∈ range 2, ∀ d ∈ range 5, (upperN i d : ℤ) = packet.rates.upper (label i) d) i
    (mem_range.mpr hi) d (mem_range.mpr (by omega))

theorem caps_nat (d : ℕ) (hd : d ≤ 4) : packet.rates.cap .nil d = capN d :=
  (by decide +kernel : ∀ d ∈ range 5, packet.rates.cap .nil d = capN d) d (mem_range.mpr (by omega))

theorem dues_nat (a : Fin 80) : Dues label index.size digits table.paid runs (record a).bills
    (fun i ↦ (keepN i : ℤ)) fun i ↦ (ownN a i : ℤ)-keepN i where
  keep i hi := (by decide +kernel : ∀ i ∈ range 2, (keepN i : ℤ) = runs.keep (digits (label i))) i (mem_range.mpr hi)
  due i hi := (by decide +kernel : ∀ a, ∀ i ∈ range 2, (ownN a i : ℤ)-keepN i =
    bif table.paid (digits (label i)) then (record a).bills.lo (digits (label i)) else 0) a i (mem_range.mpr hi)

theorem starts (a : Fin 80) : Rule.StartLaw (record a).chain (record a).kept.value := by revert a; decide +kernel

/-- The one nonempty place of all eighty sites. -/
theorem place_laws : ∀ a, Rule.rangeOk ((record a).floorOk rateN) 1 1 = true := by decide +kernel
theorem place_tests (a : Fin 80) (i : ℕ) (low : 0 < i) (high : i < index.size) : (record a).floorOk rateN i = true :=
  Rule.rangeOk_at (place_laws a) low high

/-- The premises `safe`, `kept` and `falls` of `finite80_of_records`, at every site. -/
theorem place_premises (a : Fin 80) :
    (∀ f ∈ pair.labels, f ≠ .nil → ∀ mode : Bool, ∀ d ∈ range 5,
      0 ≤ (((record a).data place).floors packet.rates).slack mode f d) ∧
    (∀ f ∈ pair.labels, Rule.rowOk (((record a).data place).floors packet.rates) ((record a).data place).kept f = true) ∧
    ∀ f ∈ pair.labels, Rule.fallOk (((record a).data place).floors packet.rates) f = true := (record a).floors_ok (M := pair) (R := packet.rates) index_law suffixes placed
  (by decide +kernel) rates_nat (starts a) (place_tests a)

theorem tops_nat : ∀ a, ∀ mode : Bool, top.walkN ((record a).natTable rateN upperN keepN (ownN a) capN 1) mode
    (entryN a mode) (none,[]) = true := by decide +kernel
theorem parts_nat : ∀ a, ∀ mode : Bool, ∀ i ∈ top.cuts, (parts i).walkN
    ((record a).natTable rateN upperN keepN (ownN a) capN 1) mode (entryN a mode) (entryN a mode i) = true := by
  decide +kernel

abbrev intTable (a : Fin 80) : Rule.PlaceTable := (record a).table (fun b i d ↦ (rateN b i d : ℤ))
  (fun i d ↦ (upperN i d : ℤ)) (fun i ↦ (keepN i : ℤ)) (fun i ↦ (ownN a i : ℤ)-keepN i) 1

/-- The walks of one site and mode over integers. -/
theorem walks_nat (a : Fin 80) (mode : Bool) : top.walk packet.rates (((record a).data place).floors packet.rates)
      (record a).chain (intTable a) mode (fun i ↦ (entryN a mode i).int) (none,[]) = true ∧
    ∀ i ∈ top.cuts, (parts i).walk packet.rates (((record a).data place).floors packet.rates) (record a).chain
      (intTable a) mode (fun i ↦ (entryN a mode i).int) (entryN a mode i).int = true := (record a).walks_ok (m := 1) (place := place) (label := label)
  (R := packet.rates) index_law suffixes placed rates_nat (upper := upperN) uppers_nat (starts a) (place_tests a)
  (cap := capN) caps_nat (fun _ ↦ by omega) (dues_nat a) (top := top) (part := parts) (by decide +kernel)
  (by decide +kernel) (tops_nat a mode) (parts_nat a mode)

/-- **Eighty sites once more, now with the floor tests by places and every walk in natural numbers.** -/
def accepted_nat : {_F : Finite80 packet assigned (xAt sheet seed) (yAt sheet seed) root8 //
    ∀ a, ∀ f ∈ pair.labels, (record a).Stored place f} :=
  finite80_of_records packet whole paid le_rfl (by decide +kernel) root_ok factors sheet seed rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (codes := digits)
    (fun f _ ↦ (code_digits f).symm) (picks := table) Test.found Test.grid Test.box (shelf := Test.shelf) (T := Test.runs)
    (by decide +kernel) Test.paths Test.keep (by decide +kernel) suffixes placed (by decide +kernel) (by decide)
    index_law (rate := fun b i d ↦ (rateN b i d : ℤ)) (upper := fun i d ↦ (upperN i d : ℤ))
    (keepAt := fun i ↦ (keepN i : ℤ)) rates_nat uppers_nat
    (top := top) (part := parts) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) record
    starts (by decide +kernel) (fun a ↦ (place_premises a).1) (fun a ↦ (place_premises a).2.1)
    (fun a ↦ (place_premises a).2.2) payments billed (due := fun a i ↦ (ownN a i : ℤ)-keepN i) dues_nat
    (entry := fun a mode i ↦ (entryN a mode i).int) (fun a mode ↦ (walks_nat a mode).1) fun a mode ↦ (walks_nat a mode).2

end
end Domino.Motif.Bind.Assembly.RouteTest
