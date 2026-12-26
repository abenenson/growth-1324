module

public import Growth1324.Lower.Finite.Sites.RecordFromSites
public import Tests.Lower.Sites.SiteRecord
public import Tests.Lower.Check.AssembledRecord

/-! # Eighty sites through records and walks in parts

The synthetic record of `Tests.Lower.Check.AssembledRecord` again, now from eighty `SiteRecord`s, with charges read
by places and with a walk in two parts for each site and mode. The empty row is one unit instead of zero, since a
stored word is positive. The tree has three prefixes that are no labels, so the part has states to pass on.

The refusals include changes to both dues at once. Where a premise is a test, its value is proved false. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Assembly.RouteTest
open Finset Forest Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
open Checker.Direct.Chart (legal_of)
open Rule (Book KeptIndex SiteRecord SpotState Suffixes Dues)
open Rule.Test (tower leaves pack)
open Test
noncomputable section

/-! ## Two labels and their index -/

def index : KeptIndex := ⟨2,fun _ ↦ 0,fun i ↦ [1,0].getD i 0⟩

theorem index_law : index.Law 1 :=
  KeptIndex.law_of (first := fun _ ↦ 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Places 2 to 5 are prefixes. -/
def label (i : ℕ) : Forest := [.nil,leaf,tower 2,leaves 2,tower 3,leaves 3].getD i .nil

def place (f : Forest) : Option ℕ := (List.range 2).find? fun i ↦ decide (label i = f)

theorem suffixes : Suffixes label index.drop index.size 1 where
  zero := rfl
  live i a b := (by decide +kernel : ∀ i ∈ Ico 1 2, label i ≠ .nil) i (mem_Ico.mpr ⟨a,b⟩)
  down i a b := (by decide +kernel : ∀ i ∈ Ico 1 2, index.drop i < 2 ∧
    promote (label i) = label (index.drop i)) i (mem_Ico.mpr ⟨a,b⟩)
  small i hi := (by decide +kernel : ∀ i ∈ range 2, nodes (label i) ≤ 1) i (mem_range.mpr hi)

theorem placed (i : ℕ) (hi : i < index.size) : place (label i) = some i :=
  (by decide +kernel : ∀ i ∈ range 2, place (label i) = some i) i (mem_range.mpr hi)

/-! ## Eighty records -/

def column (a : Fin 80) : Book := [[pack [1,(slackAt a false leaf).toNat]]]
def row : Book := [[pack [1,1,1,1,1]]]

def record (a : Fin 80) : SiteRecord index 1 toy.length where
  chain := chainAt a
  exact := column a
  masked := column a
  kept := row
  power := 12
  point _ := pointAt a
  expo _ := expoAt a
  discount _ := discountAt a
  bills := billsAt a
  exact_ok := by revert a; decide +kernel
  masked_ok := by revert a; decide +kernel
  kept_ok := by decide +kernel

def keepAt (i : ℕ) : ℤ := [1125177934813463,0].getD i 0
def dueAt (a : Fin 80) (i : ℕ) : ℤ := [0,leafBill a].getD i 0

theorem dues (a : Fin 80) :
    Dues label index.size digits table.paid runs (record a).bills keepAt (dueAt a) where
  keep i hi := (by decide +kernel : ∀ i ∈ range 2, keepAt i = runs.keep (digits (label i))) i (mem_range.mpr hi)
  due i hi := (by decide +kernel : ∀ a, ∀ i ∈ range 2, dueAt a i =
    bif table.paid (digits (label i)) then (record a).bills.lo (digits (label i)) else 0) a i (mem_range.mpr hi)

/-! ## The tree and its walk -/

def top : Rule.Plot := .node true 1 true 0 (.part 0) .nil

def bad : ℕ → Rule.Plot
  | 0 => .node false 2 false 0 (.node false 4 false 0 .nil .nil)
      (.node false 3 true 1 (.node false 5 true 0 .nil .nil) .nil)
  | _ => .nil

/-- A refused tree. The last gap of three leaves is a pair of leaves, which is no label here. The node names the
empty gap instead, so it is not a step. -/
theorem wrong_gap : (Rule.Plot.tree label top bad).grows .nil = false := by decide +kernel

/-- The part that is used, with three prefixes. -/
def parts : ℕ → Rule.Plot
  | 0 => .node false 2 false 0 (.node false 4 false 0 .nil .nil) (.node false 3 true 1 .nil .nil)
  | _ => .nil

/-- What the leaf passes on. The chain is zero at every depth, so this is the same at all eighty sites. -/
def entry (_ : Fin 80) (mode : Bool) : ℕ → SpotState
  | 0 => (some (.initial (bif mode then 0 else 1)),[(13962428658110000,0)])
  | _ => (none,[])

abbrev rate (b : Bool) (i d : ℕ) : ℤ := packet.rates.rate b (label i) d
abbrev upper (i d : ℕ) : ℤ := packet.rates.upper (label i) d

abbrev walk (D : SiteRecord index 1 toy.length) (due : ℕ → ℤ) (mode : Bool) (e : ℕ → SpotState) (x : SpotState)
    (g : Rule.Plot) : Bool :=
  g.walk packet.rates ((D.data place).floors packet.rates) D.chain (D.table rate upper keepAt due 1) mode e x

theorem tops : ∀ a, ∀ mode : Bool, walk (record a) (dueAt a) mode (entry a mode) (none,[]) top = true := by
  decide +kernel

theorem walks : ∀ a, ∀ mode : Bool, ∀ i ∈ top.cuts,
    walk (record a) (dueAt a) mode (entry a mode) (entry a mode i) (parts i) = true := by decide +kernel

/-! ## The accepted route -/

/-- The builder with the premises that the refusals exchange left open. -/
local macro "route" D:term:max due:term:max d:term:max e:term:max t:term:max w:term:max : term =>
  `(finite80_of_records packet whole paid le_rfl (by decide +kernel) root_ok factors sheet seed rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (codes := digits)
    (fun f _ ↦ (code_digits f).symm) (picks := table) Test.found Test.grid Test.box (shelf := Test.shelf) (T := Test.runs)
    (by decide +kernel) Test.paths Test.keep (by decide +kernel) suffixes placed (by decide +kernel) (by decide)
    index_law (rate := rate) (upper := upper) (keepAt := keepAt) (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
    (top := top) (part := parts) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) $D
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    payments billed (due := $due) $d (entry := $e) $t $w)

/-- **Eighty sites, from records with stored words and from walks in parts, give the finite record.** -/
def accepted : {_F : Finite80 packet assigned (xAt sheet seed) (yAt sheet seed) root8 //
    ∀ a, ∀ f ∈ pair.labels, (record a).Stored place f} := route record dueAt dues entry tops walks

theorem small (low : stanleyWilf1324 < 11000001/1000000) : packet.law.Small Eight.reciprocal8 :=
  accepted.1.small low

/-! ## Refused at one or more sites -/

/-- The entry of the other mode, and one with the height one unit up: refused at every site, in both modes. -/
theorem entries_refused : ∀ a, ∀ mode : Bool,
    walk (record a) (dueAt a) mode (entry a (!mode)) (none,[]) top = false ∧
    walk (record a) (dueAt a) mode (fun _ ↦ ((entry a mode 0).1,[(13962428658110000,1)])) (none,[]) top = false := by
  decide +kernel

/-- One unit more in the leaf's slack is not paid, at any site. -/
theorem slack_refused : ∀ a : Fin 80, ∀ mode : Bool,
    walk {record a with
        exact := [[pack [1,(slackAt a false leaf).toNat+1]]], masked := [[pack [1,(slackAt a false leaf).toNat+1]]]
        exact_ok := by revert a; decide +kernel, masked_ok := by revert a; decide +kernel}
      (dueAt a) mode (entry a mode) (none,[]) top = false := by decide +kernel

/-- Site `a` with the slack columns of site `b`. -/
def borrow (a b : Fin 80) : SiteRecord index 1 toy.length :=
  {record a with exact := column b, masked := column b, exact_ok := (record b).exact_ok, masked_ok := (record b).masked_ok}

/-- The columns of site 0 read as those of site 1 pass, since site 1 allows larger slacks here. The columns of
site 1 read as those of site 0 are refused. So the walk refuses columns of another site in one direction only. -/
theorem borrowed : (∀ mode : Bool, walk (borrow 1 0) (dueAt 1) mode (entry 1 mode) (none,[]) top = true) ∧
    ∀ mode : Bool, walk (borrow 0 1) (dueAt 0) mode (entry 0 mode) (none,[]) top = false := by decide +kernel

/-- Three refused columns bill the empty label, omit the leaf bill, or move it to the empty label. -/
theorem dues_refused : ∀ a : Fin 80, ∀ c ∈ [[emptyBill a,leafBill a],[0,0],[leafBill a,0]],
    ¬∀ i ∈ range 2, c.getD i 0 =
      bif table.paid (digits (label i)) then (record a).bills.lo (digits (label i)) else 0 := by decide +kernel

/-! ## Refused by the type of a record

A record cannot be given without its stored words. -/

/-- error: Tactic `decide` proved that the proposition
  Book.ok [] (5 * 1) = true
is false -/
#guard_msgs in
example (a : Fin 80) : SiteRecord index 1 toy.length :=
  {record a with kept := [], kept_ok := by decide +kernel}

/-- error: Fields missing: `kept_ok` -/
#guard_msgs in
example (a : Fin 80) : SiteRecord index 1 toy.length where
  chain := chainAt a
  exact := column a
  masked := column a
  kept := row
  power := 12
  point _ := pointAt a
  expo _ := expoAt a
  discount _ := discountAt a
  bills := billsAt a
  exact_ok := (record a).exact_ok
  masked_ok := (record a).masked_ok

/-- error: Tactic `decide` proved that the proposition
  walk (record 14) (dueAt 14) false (entry 14 true) (none, []) top = true
is false -/
#guard_msgs in
example : walk (record 14) (dueAt 14) false (entry 14 true) (none,[]) top = true := by decide +kernel

end
end Domino.Motif.Bind.Assembly.RouteTest
