module

public import Growth1324.Lower.Check.AssembledRecord
public import Tests.Lower.Samples.TargetTableSound

/-! # Controls for the finite record

One complete record for a synthetic table: two labels, two marks at the origin, one copy, and eighty sites
that differ in their points, bills, chains and slacks. Every numerical premise is decided by the kernel. The
two prices come from the packed chart of the bracket, whose codes are the same.

Then five defects are refused, each beside the same term without the defect. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.Bind.Assembly.Test
open Finset Forest Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
open Checker.Direct.Chart (menu RowsPaid wholeOk legal_of fromLedger)
open Checker.Direct.Chart.Bracket (config offer board target verified)
open Checker.Direct.Chart.Slice (axis column)
noncomputable section

/-! ## Labels, sources and one copy -/

def leaf : Forest := .node .nil .nil

def pair : Menu where
  labels := {.nil,leaf}
  empty := by decide +kernel
  singleton := by decide +kernel
  closed := by decide +kernel
  internal := by decide +kernel

abbrev toy : List (Code × Mark) := [([],⟨3500000000000000,0,0⟩),([1],⟨3600000000000000,0,0⟩)]

theorem whole : wholeOk toy = true := by decide +kernel

/-- The comparisons of the two sources, from the quotes and cells of the bracket. -/
theorem priced : (menu toy (legal_of whole)).Checked (1000000/11000001)
    (11000001/1000000 - joint (1000000/11000001) [] []) := by
  have result := fromLedger (x := fun p ↦ axis (column p)) (y := column) (ps := toy) (g := board)
    (h := config) (f := offer) target (legal_of whole) verified (by decide +kernel) (by decide +kernel)
  simpa only [Nat.cast_ofNat] using result

theorem paid : RowsPaid toy (1000000/11000001) (11000001/1000000 - joint (1000000/11000001) [] []) 0
    toy.length := fun i j _ _ _ ↦ priced i j

/-- One copy: the label `1` from the source `1`, with no gap deleted. -/
def sheet : Copy.Sheet (10^16) 11125177934813463 11267831542479283 (sourceCodes toy) where
  rows := [⟨[1],1,[],[0,1],10^16⟩]
  good := by decide +kernel
  labels := by decide +kernel

abbrev seed : Fin (sourceCodes toy).length := ⟨0,by decide⟩

theorem factors : floorTest (10^16) 11125177934813463 11267831542479283 = true := by decide +kernel

/-! ## Rates, runs and the lower bounds of the retained sums -/

def flat : RateTable := ⟨fun _ _ _ ↦ baseN,fun _ _ ↦ baseN,fun _ _ ↦ baseN⟩

theorem flat_ok : RateLaw pair flat := by decide +kernel

abbrev packet : LawPacket pair := packetOf flat flat_ok

/-- Only the empty run occurs, and it is one. -/
def shelf : Shelf := .tip [] ⟨10^16,10^16⟩

def runs : RunTable := runTable shelf.read fun p ↦ if p = [] then 1125177934813463 else 0

theorem grid : config.g = Join.grid := by decide +kernel

theorem box : rootOK config 48 = true := by decide +kernel

theorem paths : PathLaw shelf.read (picksOf sheet) runs := by decide +kernel

/-- For these two values the open premise is elementary: the empty code from the root box, the others from
the sign. -/
theorem keep (p : Code) : tick (runs.keep p) ≤ coefficient Join.grid root8 p := by
  by_cases h : p = []
  · subst h
    have lo : ((config.root.lo : ℕ) : ℝ) ≤ root8 := by
      have v := (root_valid box (r := root8) (by rw [grid]; exact root_ok)).holds
      exact v.1
    have e : coefficient Join.grid root8 [] = turn root8 := by
      rw [coefficient,empty_retained,origin root_ok,← (turn_eq root_ok).1,(turn_eq root_ok).2]
    rw [e,turn,le_sub_iff_add_le,le_div_iff₀ (by norm_num [unit])]
    refine le_trans ?_ lo
    change (((1125177934813463 : ℤ) : ℝ)/10^16+1)*((unit : ℕ) : ℝ) ≤ _
    norm_num [unit,config]
  · have z : runs.keep p = 0 := ite_eq_right h
    rw [z,tick_zero]
    exact div_nonneg (Wider.retain_nn ..) (positive root_ok).2.le

/-! ## Eighty sites -/

/-- The trial point of each site, over 10^4. -/
def points : List ℤ := [1400,1600,1700,1900,2200,2600,3300,4700,4000,3300,2600,2000,1300,600,0,-600,-1300,
  -1900,-2500,-3100,-3700,-4300,-3400,-2600,-2200,-1900,-1700,-1600,-1400,-1300,-1200,-1200,-1100,-1000,
  -1000,-900,-900,-900,-800,-800,-800,-700,-700,-700,-700,-600,-600,-600,-600,-600,-600,-500,-500,-500,-500,
  -500,-500,-500,-500,-500,-400,-400,-400,-400,-400,-400,-400,-400,-400,-400,-400,-400,-400,-400,-300,-300,
  -300,-300,-300,-300]

/-- Every site has its own entry, so the default below is never read. -/
theorem points_present : points.length = 80 := by decide +kernel

def pointAt (a : Fin 80) : ℤ := points.getD a.val 0
def expoAt (a : Fin 80) : ℤ := (4956*payoff (shift 0 0 a) (pointAt a)-441*10^20)/236000000
def discountAt (a : Fin 80) : ℤ := climb Bind.deep 12 (begin30 12 (expoAt a))*10^16/Bind.deep

def emptyBill (a : Fin 80) : ℤ := 3500000000000000*discountAt a/unit16
def leafBill (a : Fin 80) : ℤ := (3600000000000000*discountAt a-(emptyBill a+1)*unit16)/unit16

def billsAt (a : Fin 80) : BillTable where
  lo p := if p = [] then emptyBill a else leafBill a
  hi p := if p = [] then emptyBill a+1 else leafBill a+2

/-- The largest chain that the bills allow. -/
def chainAt (a : Fin 80) : ChainTable := ⟨unit16+1125177934813463+emptyBill a,11125177934813463,fun _ ↦ 0⟩

/-- The largest slack that the pass of the leaf pays. -/
def slackAt (a : Fin 80) (_ : Bool) (_ : Forest) : ℤ :=
  ((chainAt a).a+leafBill a)*unit16/baseN-unit16

def data (a : Fin 80) : SiteData toy.length where
  chain := chainAt a
  slack := slackAt a
  empty _ := 0
  kept _ := none
  power := 12
  point _ := pointAt a
  expo _ := expoAt a
  discount _ := discountAt a
  bills := billsAt a

def table : Rule.PickTable ℕ := ⟨1,0,fun _ ↦ 33,fun _ ↦ 0⟩

def tree : Rule.Grove := .node true leaf (true,.nil) .nil .nil

theorem found : table.pickOk (numbered sheet) = true := by decide +kernel

theorem safe (a : Fin 80) : ∀ f ∈ pair.labels, f ≠ .nil → ∀ mode : Bool, ∀ d ∈ range 5,
    0 ≤ ((data a).floors packet.rates).slack mode f d := by
  revert a
  decide +kernel

theorem payments : ∀ a, ∀ i : Fin toy.length, PayLaw (data a).power
    (shift (toy.get i).2.x (toy.get i).2.y a) ((data a).point i) ((data a).expo i) ((data a).discount i) := by
  decide +kernel

theorem billed : ∀ a, BillLaw (picksOf sheet) none (budgetOf sheet seed)
    (fun t ↦ (data a).discount (home (sourceOf sheet seed t))) runs (data a).chain (data a).bills := by
  decide +kernel

/-- A missing discount that is read as zero passes every payment test. Only the bills refuse it. So the
presence of a stored discount has to be tested where it is read. -/
theorem zero_discount : (∀ a, ∀ i : Fin toy.length, PayLaw (data a).power
    (shift (toy.get i).2.x (toy.get i).2.y a) ((data a).point i) ((data a).expo i) 0) ∧
    ∀ a, ¬BillLaw (picksOf sheet) none (budgetOf sheet seed) (fun _ ↦ 0) runs (data a).chain
      (data a).bills := by
  decide +kernel

theorem walked : ∀ a, ∀ mode : Bool, tree.walk packet.rates ((data a).floors packet.rates) (data a).chain
    ((data a).charges digits table runs) mode (none,[]) = true := by
  decide +kernel

/-! ## The accepted record -/

/-- The builder with the parts that the refusals exchange left open. -/
local macro "record" P:term:max p:term:max t:term:max h:term:max D:term:max w:term:max : term =>
  `(finite80_of_parts $P whole $p le_rfl (by decide +kernel) root_ok factors sheet seed rfl (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (codes := digits) (fun f _ ↦ (code_digits f).symm) (t := $t) $h
    grid box (shelf := shelf) (T := runs) (by decide +kernel) paths keep (by decide +kernel) (tree := tree)
    (by decide +kernel) (by decide +kernel) $D (by decide +kernel) (by decide +kernel) safe
    (by decide +kernel) (by decide +kernel) payments billed $w)

def assigned : Assignment pair (copiesOf sheet seed root_ok (floors_of_test root_ok factors)
    (legal_of whole) rfl).prices :=
  assignmentOf sheet seed root_ok (floors_of_test root_ok factors) (legal_of whole) rfl (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- **The accepted record.** -/
def accepted : Finite80 packet assigned (xAt sheet seed) (yAt sheet seed) root8 :=
  record packet paid table found data walked

/-- The leaf really picks its copy, so the record is not empty. -/
theorem picked : assigned.pick [1] = some (some ⟨0,by decide +kernel⟩) ∧ assigned.pick [] = none := by
  decide +kernel

/-- The finite half reads this record as it stands. -/
theorem small (low : stanleyWilf1324 < 11000001/1000000) : packet.law.Small Eight.reciprocal8 :=
  accepted.small low

/-- Why the copies need rounding: the product of a real factor and a budget is no whole number. -/
theorem rounding_needed : 3600000000000000*11267831542479283 % 10^16 ≠ 0 := by decide +kernel

/-! Every refusal below compares the whole diagnostic, not a part of it. -/

set_option pp.mvars false

/-! ## Refused: seventy-nine sites -/

def short (a : Fin 79) : SiteData toy.length := data a.castSucc

/-- error: Application type mismatch: The argument
  short
has type
  Fin 79 → SiteData toy.length
but is expected to have type
  Fin 80 → SiteData toy.length
in the application
  finite80_of_parts packet whole paid ⋯ ?_ root_ok factors sheet seed ⋯ ?_ ?_ ?_ ⋯ found grid box ?_ paths keep ?_ ?_ ?_
    short -/
#guard_msgs in
example : Finite80 packet assigned (xAt sheet seed) (yAt sheet seed) root8 :=
  record packet paid table found short walked

/-! ## Refused: the price test of the sources in place of the copies -/

theorem source_test : (sources toy (legal_of whole)).Checked (Cuts.rate Join.grid) (den Join.grid root8) :=
  sources_checked (menu_checked root_ok paid le_rfl)

/-- error: Type mismatch
  source_test
has type
  (sources toy ⋯).Checked (rate Join.grid) (den Join.grid root8)
but is expected to have type
  (copiesOf sheet seed root_ok ⋯ ⋯ ⋯).prices.Checked (rate Join.grid) (den Join.grid root8) -/
#guard_msgs in
example : Finite80 packet assigned (xAt sheet seed) (yAt sheet seed) root8 :=
  { accepted with test := source_test }

example : Finite80 packet assigned (xAt sheet seed) (yAt sheet seed) root8 :=
  { accepted with test := copies_checked sheet seed root_ok _ _ rfl paid le_rfl }

/-! ## Refused: two packets -/

/-- The rates of a second packet, two units higher at the leaf. One unit would still be paid at some sites. -/
def steep : RateTable :=
  ⟨fun _ f _ ↦ if f = .nil then baseN else baseN+2,fun _ _ ↦ baseN+2,fun _ _ ↦ baseN+2⟩

theorem steep_ok : RateLaw pair steep := by decide +kernel

abbrev other : LawPacket pair := packetOf steep steep_ok

/-- error: Application type mismatch: The argument
  safe
has type
  ∀ (a : Fin 80),
    ∀ f ∈ pair.labels, f ≠ nil → ∀ (mode : Bool), ∀ d ∈ range 5, 0 ≤ ((data a).floors packet.rates).slack mode f d
but is expected to have type
  ∀ (a : Fin 80),
    ∀ f ∈ pair.labels, f ≠ nil → ∀ (mode : Bool), ∀ d ∈ range 5, 0 ≤ ((data a).floors other.rates).slack mode f d
in the application
  finite80_of_parts other whole paid ⋯ ?_ root_ok factors sheet seed ⋯ ?_ ?_ ?_ ⋯ found grid box ?_ paths keep ?_ ?_ ?_
    data ?_ ?_ safe -/
#guard_msgs in
example : Finite80 other assigned (xAt sheet seed) (yAt sheet seed) root8 :=
  record other paid table found data walked

/-- The two packets differ in a test, not only in a name. -/
theorem steep_refused : ∀ a, ∀ mode : Bool, tree.walk other.rates ((data a).floors other.rates) (data a).chain
    ((data a).charges digits table runs) mode (none,[]) = false := by decide +kernel

/-! ## Refused: a pick table without the label -/

def missing : Rule.PickTable ℕ := ⟨0,0,fun _ ↦ 0,fun _ ↦ 0⟩

theorem missing_found : missing.pickOk [] = true := by decide +kernel

/-- error: Tactic `decide` proved that the proposition
  missing.pickOk (numbered sheet) = true
is false -/
#guard_msgs in
example : missing.pickOk (numbered sheet) = true := by decide +kernel

/-- error: Application type mismatch: The argument
  missing_found
has type
  missing.pickOk [] = true
but is expected to have type
  missing.pickOk (numbered sheet) = true
in the application
  @finite80_of_parts pair toy (10 ^ 16) 11125177934813463 11267831542479283 root8 packet whole toy.length paid ⋯ ?_
    root_ok factors sheet seed ⋯ ?_ ?_ ?_ digits ⋯ missing missing_found -/
#guard_msgs in
example (w : ∀ a, ∀ mode : Bool, tree.walk packet.rates ((data a).floors packet.rates) (data a).chain
    ((data a).charges digits missing runs) mode (none,[]) = true) :
    Finite80 packet assigned (xAt sheet seed) (yAt sheet seed) root8 :=
  record packet paid missing missing_found data w

/-- The same term with the test for the whole list. Its premise is false, as shown above. -/
example (h : missing.pickOk (numbered sheet) = true) (w : ∀ a, ∀ mode : Bool, tree.walk packet.rates ((data a).floors packet.rates) (data a).chain
    ((data a).charges digits missing runs) mode (none,[]) = true) :
    Finite80 packet assigned (xAt sheet seed) (yAt sheet seed) root8 :=
  record packet paid missing h data w

/-! ## Refused: the floor table of another site -/

/-- Site `a` with the slacks, and so the floors, of site `b`. -/
def borrow (a b : Fin 80) : SiteData toy.length := { data a with slack := slackAt b }

/-- error: Tactic `decide` proved that the proposition
  ∀ (mode : Bool),
    Rule.Grove.walk packet.rates ((borrow 14 15).floors packet.rates) (borrow 14 15).chain
        ((borrow 14 15).charges digits table runs) mode (none, []) tree =
      true
is false -/
#guard_msgs in
example : ∀ mode : Bool, tree.walk packet.rates ((borrow 14 15).floors packet.rates) (borrow 14 15).chain
    ((borrow 14 15).charges digits table runs) mode (none,[]) = true := by decide +kernel

example : ∀ mode : Bool, tree.walk packet.rates ((borrow 14 14).floors packet.rates) (borrow 14 14).chain
    ((borrow 14 14).charges digits table runs) mode (none,[]) = true := by decide +kernel

section
/-! With `data` and `borrow` locally irreducible, the two floor expressions fail to unify. -/
attribute [local irreducible] data borrow

/-- error: Application type mismatch: The argument
  w
has type
  ∀ (a : Fin 80) (mode : Bool),
    Rule.Grove.walk packet.rates ((borrow a 15).floors packet.rates) (data a).chain ((data a).charges digits table runs)
        mode (none, []) tree =
      true
but is expected to have type
  ∀ (a : Fin 80) (mode : Bool),
    Rule.Grove.walk packet.rates ((data a).floors packet.rates) (data a).chain ((data a).charges digits table runs) mode
        (none, []) tree =
      true
in the application
  finite80_of_parts packet whole paid ⋯ ?_ root_ok factors sheet seed ⋯ ?_ ?_ ?_ ⋯ found grid box ?_ paths keep ?_ ?_ ?_
    data ?_ ?_ safe ?_ ?_ payments billed w -/
#guard_msgs in
example (w : ∀ a, ∀ mode : Bool, tree.walk packet.rates ((borrow a 15).floors packet.rates) (data a).chain
    ((data a).charges digits table runs) mode (none,[]) = true) :
    Finite80 packet assigned (xAt sheet seed) (yAt sheet seed) root8 :=
  record packet paid table found data w

example (w : ∀ a, ∀ mode : Bool, tree.walk packet.rates ((data a).floors packet.rates) (data a).chain
    ((data a).charges digits table runs) mode (none,[]) = true) :
    Finite80 packet assigned (xAt sheet seed) (yAt sheet seed) root8 :=
  record packet paid table found data w

end

end
end Domino.Motif.Bind.Assembly.Test
