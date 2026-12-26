module

public import Growth1324.Lower.Finite.Sites.SiteRecord
public import Tests.Lower.Labels.KeptRows

/-! # Controls for the record of one site and for its walk in parts

One synthetic site with 24 labels and 18 kept rows. The numbers are those of `Tests.Lower.Walks.Rules`, which
are synthetic too. They are stored here as pages, the tree is cut at three places, and the
three parts are walked from literal entry states in both modes.

Every refusal is a theorem that the test returns `false`, or that the law fails. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.SiteTest
open Finset Forest Checker Checker.Direct Checker.Direct.Cuts
open Test hiding label names site floors index

/-! ## Labels by places -/

/-- Twelve prefixes that are no labels. They stand after the 24 stored places. -/
def prefixes : List Forest := (List.range 9).map (fun k ↦ stem (k+3))++(List.range 3).map fun k ↦ side (k+3)

def label (i : ℕ) : Forest := ((.nil::listed)++prefixes).getD i .nil

def drops : List ℕ := [0,0,1,1,2,3,3,2,3,8,9,10,11,12,13,14,15,16,17,4,19,20,21,21]
def slots : List ℕ := [1,2,3,4,5,0,0,0,6,7,8,9,10,11,12,13,14,15,0,16,17,18,0,0]
def firsts : List ℕ := [0,2,4,5,19,9,10,11,12,13,14,15,16,17,18,20,21,22]

def index : KeptIndex := ⟨24,fun i ↦ drops.getD i 0,fun i ↦ slots.getD i 0⟩

theorem index_law : index.Law 18 :=
  KeptIndex.law_of (first := fun k ↦ firsts.getD k 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem downs : ∀ i ∈ Finset.Ico 1 24, label i ≠ .nil ∧ index.drop i < 24 ∧
    promote (label i) = label (index.drop i) := by decide +kernel

theorem suffixes : Suffixes label index.drop index.size 13 where
  zero := rfl
  live i a b := (downs i (Finset.mem_Ico.mpr ⟨a,b⟩)).1
  down i a b := (downs i (Finset.mem_Ico.mpr ⟨a,b⟩)).2
  small i hi := (by decide +kernel : ∀ i ∈ range 24, nodes (label i) ≤ 13) i (Finset.mem_range.mpr hi)

def place (f : Forest) : Option ℕ := (List.range 24).find? fun i ↦ decide (label i = f)

theorem found (i : ℕ) (hi : i < index.size) : place (label i) = some i :=
  (by decide +kernel : ∀ i ∈ range 24, place (label i) = some i) i (Finset.mem_range.mpr hi)

/-! ## The stored columns -/

/-- One or two pages. -/
def book (l : List ℕ) : Book := [bif Nat.ble l.length 64 then [pack l] else [pack (l.take 64),pack (l.drop 64)]]

def exactWords : List ℕ := (empty 0).toNat::columns.map fun x ↦ x.2.1.toNat
def maskedWords : List ℕ := (empty 0).toNat::columns.map fun x ↦ x.2.2.toNat
def keptWords : List ℕ := (List.range 5).map (fun d ↦ (empty d).toNat)++rows.flatMap fun x ↦ x.2.map Int.toNat

/-- The site as it is stored. It has no sources, so nothing is said about payments here. -/
def site : SiteRecord index 18 0 where
  chain := chain
  exact := book exactWords
  masked := book maskedWords
  kept := book keptWords
  power := 0
  point := Fin.elim0
  expo := Fin.elim0
  discount := Fin.elim0
  bills := bills
  exact_ok := by decide +kernel
  masked_ok := by decide +kernel
  kept_ok := by decide +kernel

abbrev floors : FloorTable := (site.data place).floors rates

/-- The stored site has the slacks and the floor rows of `Tests.Lower.Walks.Rules`, at all 24 labels and five depths. -/
theorem floors_same : ∀ f ∈ .nil::listed, ∀ d ∈ range 5, floors.lower f d = Test.floors.lower f d ∧
    ∀ b : Bool, floors.slack b f d = Test.floors.slack b f d := by decide +kernel

theorem all_stored (i : ℕ) (hi : i < index.size) (b : Bool) : 0 < (site.data place).slack b (label i) :=
  ((site.present index_law (by decide) found hi).1 b).2

/-! ## The charges by places -/

def keepAt (i : ℕ) : ℤ := [100123456789,103300123456789,201700123456789,204900123456789,348300123456789,
  351500123456789,354700123456789,349800123456789,356200123456789,483500123456789,549100123456789,
  658300123456789,750100123456789,890500123456789,971700123456789,1075600123456789,1199600123456789,
  1260500123456789,1334100123456789,422900123456789,514200123456789,635400123456789,704400123456789,
  739200123456789].getD i 0

/-- The lower ends of the bills. Places 4 and 5 are the two labels that are not picked. -/
def dues : List ℤ := [0,-34433374485596,300000000007,400000000007,0,0,-118233374485596,-116600041152263,
  -118733374485596,1100000000007,-183033374485596,2200000000007,-250033374485596,600000000007,-323900041152263,
  2500000000007,-399866707818929,1700000000007,-444700041152263,500000000007,-171400041152263,700000000007,
  -234800041152263,-246400041152263]

theorem dues_ok : Dues label index.size wide Test.index.paid runs bills keepAt fun i ↦ dues.getD i 0 where
  keep i hi := (by decide +kernel : ∀ i ∈ range 24, keepAt i = runs.keep (wide (label i))) i
    (Finset.mem_range.mpr hi)
  due i hi := (by decide +kernel : ∀ i ∈ range 24, dues.getD i 0 =
    bif Test.index.paid (wide (label i)) then bills.lo (wide (label i)) else 0) i (Finset.mem_range.mpr hi)

/-- The indexed reader is `chargesOf` at all 24 labels, by the theorem and by evaluation. -/
theorem charges_same (i : ℕ) (hi : i < 24) :
    chargesAt chain keepAt (fun i ↦ dues.getD i 0) index.drop 13 i = due (label i) :=
  chargesAt_eq suffixes dues_ok hi

theorem charges_evaluated : ∀ i ∈ range 24,
    chargesAt chain keepAt (fun i ↦ dues.getD i 0) index.drop 13 i = due (label i) := by decide +kernel

def reader (due : List ℤ) : PlaceTable := site.table (fun b i d ↦ rates.rate b (label i) d)
  (fun i d ↦ rates.upper (label i) d) keepAt (fun i ↦ due.getD i 0) 13

theorem reader_agrees : (reader dues).Agrees label index.size rates floors due :=
  site.table_agrees suffixes found (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) dues_ok

/-! ## The tree with three cuts -/

def path : List (Bool × ℕ × Bool × ℕ) → Plot
  | [] => .nil
  | (own,p,top,k)::l => .node own p top k (path l) .nil

/-- The first cut leaves out the children of a label, the second the children with all their siblings, and the
third a sibling. -/
def top : Plot := .node true 1 true 0
  (.node true 2 false 0
    (.node true 4 false 0 (path [(true,19,false,0),(true,20,false,0),(true,21,false,0),(true,22,false,0)])
      (.node true 5 false 1 (.part 0) (.part 2)))
    (.node true 3 true 1 (.part 1) .nil)) .nil

def part : ℕ → Plot
  | 0 => path [(false,24,false,3),(false,25,false,8),(false,26,false,9),(false,27,false,10),(false,28,false,11),
      (false,29,false,12),(false,30,false,13),(false,31,false,14),(false,32,false,15),(true,18,false,16)]
  | 1 => .node true 7 false 0 (path [(false,33,false,0),(false,34,false,0),(false,35,false,0),(true,23,false,0)])
      (.node true 8 true 3 (path [(true,9,true,8),(true,10,true,9),(true,11,true,10),(true,12,true,11),
        (true,13,true,12),(true,14,true,13),(true,15,true,14),(true,16,true,15),(true,17,true,16)]) .nil)
  | 2 => .node true 6 true 2 .nil .nil
  | _ => .nil

/-- The parts put back give the tree of `Tests.Lower.Walks.Rules`. -/
theorem tree_same : Plot.tree label top part = Test.tree := by rfl

theorem inside : top.inside 24 = true ∧ ∀ i ∈ top.cuts, (part i).inside 24 = true := by decide +kernel

/-- The shape in parts. `name` gives the label at each cut. -/
def name (i : ℕ) : Forest := label ([5,3,2].getD i 0)

theorem shape : (Plot.tree label top part).grows .nil = true :=
  Crown.grows_fill (name := name) (by decide +kernel) (by decide +kernel)

/-! ## Entry states and walks -/

/-- What arrives at the three cuts, for each mode: the hint, then ceilings and heights from the last vertex
back. -/
def entry : Bool → ℕ → SpotState
  | false, 0 => (some (.seen false 1 0),[(13965728658110000,2433575673619630),(18960428658110060,300000000000005),
      (18961428658110060,200000000000003)])
  | true, 0 => (some (.seen false 1 0),[(13965728658110000,2354071765192988),(18961428658110060,200000000000003),
      (18962428658110060,150000000000001)])
  | false, 1 => (some (.seen false 1 0),[(13965728658110000,2354071765192988),(18961428658110060,200000000000003)])
  | true, 1 => (some (.seen true 1 0),[(15862428658110000,2313702614982128),(18962428658110060,150000000000001)])
  | false, 2 => (some (.initial 2),[(18960428658110060,300000000000005),(18961428658110060,200000000000003)])
  | true, 2 => (some (.initial 1),[(18961428658110060,200000000000003),(18962428658110060,150000000000001)])
  | _, _ => (none,[])

theorem top_ok : ∀ mode : Bool, top.walk rates floors chain (reader dues) mode (entry mode) (none,[]) = true := by
  decide +kernel

theorem part_ok0 : ∀ mode : Bool, (part 0).walk rates floors chain (reader dues) mode (entry mode)
    (entry mode 0) = true := by decide +kernel
theorem part_ok1 : ∀ mode : Bool, (part 1).walk rates floors chain (reader dues) mode (entry mode)
    (entry mode 1) = true := by decide +kernel
theorem part_ok2 : ∀ mode : Bool, (part 2).walk rates floors chain (reader dues) mode (entry mode)
    (entry mode 2) = true := by decide +kernel

/-- **The whole walk of `Tests.Lower.Walks.Rules`, with `chargesOf`, from four separate walks over places.** -/
theorem whole (mode : Bool) : Test.tree.walk rates floors chain due mode (none,[]) = true := by
  rw [← tree_same]
  refine Plot.walk_tree suffixes reader_agrees inside.1 inside.2 (top_ok mode) fun i hi ↦ ?_
  have c : i = 0 ∨ i = 2 ∨ i = 1 := by simpa [top,Plot.cuts,path] using hi
  rcases c with rfl|rfl|rfl
  exacts [part_ok0 mode,part_ok2 mode,part_ok1 mode]

/-! ## Refused: a wrong entry state -/

/-- The same entries with one of them changed. -/
def swap (e : ℕ → SpotState) (i : ℕ) (x : SpotState) : ℕ → SpotState := fun j ↦ if j = i then x else e j

/-- A height one unit up or down, a ceiling one unit up, another depth, another trigger, another flag, a missing
position and the entry of another cut. The parts are not even looked at. -/
theorem entries_refused : ∀ mode : Bool, ∀ x ∈ ([
      (0,(some (.seen false 1 0),[(13965728658110000,(entry mode 0).2.head!.2+1)]++(entry mode 0).2.tail)),
      (0,(some (.seen false 1 0),[(13965728658110000,(entry mode 0).2.head!.2-1)]++(entry mode 0).2.tail)),
      (0,(some (.seen false 1 0),[(13965728658110001,(entry mode 0).2.head!.2)]++(entry mode 0).2.tail)),
      (0,(some (.seen false 1 1),(entry mode 0).2)),
      (0,(some (.seen false 2 0),(entry mode 0).2)),
      (0,(some (.seen true 1 0),(entry mode 0).2)),
      (0,((entry mode 0).1,(entry mode 0).2.tail)),
      (0,entry mode 1),(1,entry mode 0),(2,entry mode 1),(1,entry (!mode) 1)] : List (ℕ × SpotState)),
    top.walk rates floors chain (reader dues) mode (swap (entry mode) x.1 x.2) (none,[]) = false := by
  decide +kernel

/-! ## Refused: a changed table -/

/-- The site with other slacks at depth zero. -/
def moved (e m : Book) (h : e.ok 24 = true ∧ m.ok 24 = true) : SiteRecord index 18 0 :=
  {site with exact := e, masked := m, exact_ok := h.1, masked_ok := h.2}

def walked (D : SiteRecord index 18 0) (due : List ℤ) (mode : Bool) (g : Plot) (x : SpotState)
    (e : ℕ → SpotState) : Bool :=
  g.walk rates ((D.data place).floors rates) chain (D.table (fun b i d ↦ rates.rate b (label i) d)
    (fun i d ↦ rates.upper (label i) d) keepAt (fun i ↦ due.getD i 0) 13) mode e x

/-- One unit more at one label, in the exact mode. Every such label is refused where its own payment is tested:
the label in the top tree, the last of part 0 and the last of part 1. -/
def upAt (i : ℕ) : List ℕ := exactWords.modify i (·+1)

theorem slack_refused :
    walked (moved (book (upAt 1)) site.masked (by decide +kernel)) dues false top (none,[]) (entry false) = false ∧
    walked (moved (book (upAt 18)) site.masked (by decide +kernel)) dues false (part 0) (entry false 0)
      (entry false) = false ∧
    walked (moved (book (upAt 17)) site.masked (by decide +kernel)) dues false (part 1) (entry false 1)
      (entry false) = false := by decide +kernel

/-- The two modes exchanged. The masked walk then asks for the larger slacks. -/
theorem modes_refused : walked (moved site.masked site.exact (by decide +kernel)) dues true top (none,[])
    (entry true) = false := by decide +kernel

/-! ## Refused: a wrong charge -/

/-- The two labels that are not picked have entries of both signs in the bill table. No column that repeats one
of them passes the test of the column. -/
def billed (i : ℕ) : List ℤ := dues.set i (bills.lo (wide (label i)))

theorem skipped_refused : ∀ i ∈ [4,5], (billed i).getD i 0 ≠ 0 ∧
    ¬∀ j ∈ range 24, (billed i).getD j 0 =
      bif Test.index.paid (wide (label j)) then bills.lo (wide (label j)) else 0 := by decide +kernel

/-- Both changed labels differ from `chargesOf`, as do places 19 and 22 for the change at 4. -/
theorem skipped_seen : ∀ i ∈ [(4,4),(4,19),(4,22),(5,5)],
    chargesAt chain keepAt (fun j ↦ (billed i.1).getD j 0) index.drop 13 i.2 ≠ due (label i.2) := by
  decide +kernel

/-- Replace keepAt at each place 1 to 23 by the preceding or following value, including the default at 24. -/
theorem neighbour_refused : ∀ i ∈ Finset.Ico 1 24, ∀ j ∈ [i-1,i+1],
    chargesAt chain (fun k ↦ if k = i then keepAt j else keepAt k) (fun k ↦ dues.getD k 0) index.drop 13 i ≠
      due (label i) := by decide +kernel

/-- A promotion pointer to the neighbouring place. -/
theorem pointer_refused : ∀ i ∈ Finset.Ico 2 24,
    chargesAt chain keepAt (fun k ↦ dues.getD k 0) (fun k ↦ if k = i then index.drop k-1 else index.drop k) 13 i ≠
      due (label i) := by decide +kernel

/-! ## Refused: words that are not stored -/

theorem words_accepted : (book keptWords).ok 90 = true ∧ (book exactWords).ok 24 = true := by decide +kernel

/-- Of the kept rows: the whole column absent, a column of zeros, only its first row zero, one row short, one row
long, and one zero word in the middle. -/
theorem kept_refused : Book.ok [] 90 = false ∧ Book.ok [[0,0]] 90 = false ∧
    (book ([0,0,0,0,0]++keptWords.drop 5)).ok 90 = false ∧ (book (keptWords.take 85)).ok 90 = false ∧
    (book (keptWords++keptWords.take 5)).ok 90 = false ∧ (book (keptWords.set 47 0)).ok 90 = false := by
  decide +kernel

/-- Of a slack column: the last word absent, one word too many, one more page, a missing first page, a word with
its highest bit set and a single bit past the last word. -/
theorem slacks_refused : (book (exactWords.take 23)).ok 24 = false ∧ (book (exactWords++[5])).ok 24 = false ∧
    Book.ok [[pack exactWords,0]] 24 = false ∧ Book.ok [[],[pack exactWords]] 24 = false ∧
    (book (exactWords.set 7 (2^63))).ok 24 = false ∧ Book.ok [[pack exactWords+2^(64*24)]] 24 = false := by
  decide +kernel

/-- The greatest word that is accepted, and the least. -/
theorem word_edges : (book (exactWords.set 7 (2^63-1))).ok 24 = true ∧ (book (exactWords.set 7 1)).ok 24 = true := by
  decide +kernel

/-! ## Why the record asks for stored words

With `z` zero and `a` equal to the base, a column that is not there passes every test of the laws. The nine labels
and the slacks are those of `Tests.Lower.Labels.KeptRows`, and the rates are flat. -/

def flat : RateTable := ⟨fun _ _ _ ↦ baseN,fun _ _ ↦ baseN,fun _ _ ↦ baseN⟩
def still : ChainTable := ⟨baseN,11000000000000007,fun _ ↦ 0⟩
def nothing : FloorTable := four.floors still flat zero (placeBy Test.names wide) (Book.value [])

/-- **A warning, not a refusal.** The kept column is absent, and `StartLaw`, `first`, `safe`, `rowOk` and `fallOk`
all hold. Only the test of stored words refuses it. -/
theorem absent_passes : RateLaw demo flat ∧ StartLaw still (Book.value []) ∧ 0 ≤ Book.value [] 0 ∧
    (∀ f ∈ demo.labels, f ≠ .nil → ∀ mode : Bool, ∀ d ∈ range 5, 0 ≤ nothing.slack mode f d) ∧
    (∀ f ∈ demo.labels, rowOk nothing (four.rowAt (placeBy Test.names wide) (Book.value [])) f = true) ∧
    (∀ f ∈ demo.labels, fallOk nothing f = true) ∧ Book.ok [] 20 = false := by decide +kernel

/-! ## A changed column can pass the local row checks

The stored words, StartLaw, rowOk and fallOk pass when each kept row is replaced
by the row of the empty label. The example also shows that at least one word changes.
It does not test a column taken from another site. -/

def foreign : SiteRecord index 18 0 :=
  {site with kept := book ((List.replicate 18 (keptWords.take 5)).flatten), kept_ok := by decide +kernel}

theorem foreign_passes : StartLaw chain foreign.kept.value ∧
    (∀ f ∈ .nil::listed, rowOk ((foreign.data place).floors rates) (foreign.data place).kept f = true) ∧
    (∀ f ∈ .nil::listed, fallOk ((foreign.data place).floors rates) f = true) ∧
    ∃ i < 90, foreign.kept.word i ≠ site.kept.word i := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,5,by decide,by decide +kernel⟩

end Domino.Motif.Bind.Rule.SiteTest
