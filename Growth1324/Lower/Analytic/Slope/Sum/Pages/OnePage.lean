module

public import Growth1324.Lower.Analytic.Slope.Packed.PromotedLine.RecordTables
public import Growth1324.Lower.Analytic.Slope.Rows.EnclosingRows

/-! # One page of labels: stored rows, rates and the fourteen sums in one Boolean

A page is a list of entries. An entry holds a label, its stored record and its three
rates at each of the five depths. `pageOk` walks once over the rows, adds the fourteen cells and compares them with
literals.

Every read goes through `Option`. A missing stopped row, a missing promoted row and a missing rate make `pageOk` false
before any number is used. `pageOk` reads the rates of the entry, and `ratesOk` compares these with the rate table.

`sheet_facts` gives `PageFacts` for the table rows. The proof uses label lookup via `find_entry`, while `pageOk` reads entries directly. -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory.SlopePage
open Forest Station Spatial Arith
open Arith.Pack (nf nf_eq)
open Arith.Pack.Stored (Rec Row find rowOf stopOf)
noncomputable section

/-! ## 1. Numbers before sums -/

section Force
variable {β : Type} {q : ℕ}

def sealInt (z : ℤ) (k : ℤ → β) : β :=
  match z with
  | .ofNat n => nf n fun n ↦ k (.ofNat n)
  | .negSucc n => nf n fun n ↦ k (.negSucc n)

theorem sealInt_eq (z : ℤ) (k : ℤ → β) : sealInt z k = k z := by
  cases z <;> simp only [sealInt,nf_eq]

/-- Evaluation of both ends and the flag before the rest. The value does not change. -/
def sealCell (c : Compact.Cell q) (k : Compact.Cell q → β) : β :=
  sealInt c.lo fun lo ↦ sealInt c.hi fun hi ↦ cond c.ok (k ⟨lo,hi,true⟩) (k ⟨lo,hi,false⟩)

theorem sealCell_eq (c : Compact.Cell q) (k : Compact.Cell q → β) : sealCell c k = k c := by
  obtain ⟨lo,hi,ok⟩ := c
  cases ok <;> simp only [sealCell,sealInt_eq,cond]

def force : List (Compact.Cell q) → (List (Compact.Cell q) → β) → β
  | [], k => k []
  | c :: l, k => sealCell c fun c ↦ force l fun l ↦ k (c :: l)

theorem force_eq (l : List (Compact.Cell q)) (k : List (Compact.Cell q) → β) : force l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons c l ih => rw [force,sealCell_eq,ih]

theorem add_zeroCell (a : Compact.Cell q) : a+Compact.Cell.zero = a :=
  cell_eq (Int.add_zero _) (Int.add_zero _) (Bool.and_true _)

theorem zero_addCell (a : Compact.Cell q) : Compact.Cell.zero+a = a :=
  cell_eq (Int.zero_add _) (Int.zero_add _) (Bool.true_and _)

theorem add_assocCell (a b c : Compact.Cell q) : a+b+c = a+(b+c) :=
  cell_eq (Int.add_assoc _ _ _) (Int.add_assoc _ _ _) (Bool.and_assoc _ _ _)

theorem listCell_append {α : Type} (v : α → Compact.Cell q) (L M : List α) :
    listCell v (L++M) = listCell v L+listCell v M := by
  induction L with
  | nil => exact (zero_addCell _).symm
  | cons j L ih => rw [List.cons_append,listCell,listCell,ih,add_assocCell]
end Force

/-! ## 2. Entries -/

/-- The three rates that a row reads: masked, masked for the promoted label, and exact. -/
structure Tick3 where
  masked : ℤ
  parent : ℤ
  plain : ℤ

structure Entry where
  u : Forest
  r : Rec
  w : List Tick3

abbrev C20 := Compact.Cell (12+8)

/-- What a row adds to each sum, from its two prices, its promoted row and its stopped row. -/
def outs (p : Prices8 8) (x y : Row) : Cells
  | .val i => p.toll*(termsOf x.jets).val i
  | .slope i => p.toll*(termsOf x.jets).slope i
  | .stopped => p.adjust*contract6 SeenJoin.seenFactors (termsOf y.jets)
  | .mass => absCell p.toll

def addRow (acc : List C20) (w : Tick3) (x y : Row) (k : List C20 → Bool) : Bool :=
  sealCell (logTicks w.masked w.parent) fun t ↦ sealCell (logTicks w.plain w.masked) fun a ↦
    force (List.zipWith (· + ·) acc (slots.map (outs ⟨t,a⟩ x y))) k

/-- The rows of one label. A missing rate, promoted row or stopped row gives `false`. -/
def addDepths (e : Entry) : List ℕ → List C20 → (List C20 → Bool) → Bool
  | [], acc, k => k acc
  | d :: ds, acc, k =>
    match e.w[d]?, e.r.prom[d]?, e.r.stop[d]? with
    | some w, some x, some y => addRow acc w x y fun acc ↦ addDepths e ds acc k
    | _, _, _ => false

def pageGo : List Entry → List C20 → List C20 → Bool
  | [], acc, c => decide (acc = c)
  | e :: E, acc, c => addDepths e (List.range 5) acc fun acc ↦ pageGo E acc c

/-- THE BOOLEAN OF ONE PAGE: the fourteen sums over all its rows equal the literals `c`. -/
def pageOk (E : List Entry) (c : List C20) : Bool := pageGo E (slots.map fun _ ↦ .zero) c

/-- The literals of a page by their names. A missing literal is a cell whose flag is not set. -/
def place : Slot → ℕ
  | .val i => i.val
  | .slope i => 6+i.val
  | .stopped => 12
  | .mass => 13

def readCells (c : List C20) : Cells := fun s ↦ c.getD (place s) ⟨0,0,false⟩

theorem read_slots (A : Cells) (s : Slot) : readCells (slots.map A) s = A s := by
  cases s with
  | val i => fin_cases i <;> rfl
  | slope i => fin_cases i <;> rfl
  | stopped => rfl
  | mass => rfl

/-! ## 3. The sums -/

/-- The rows of a page, label by label. -/
def rowsOf (E : List Entry) : List (ℕ × Forest) := E.flatMap fun e ↦ (List.range 5).map fun d ↦ (d,e.u)

section Sound
variable {t : Ticks} {row stop : Rows}

/-- At each depth below five where all three reads succeed, the entry gives the same slot contributions as the row families. -/
def Matches (t : Ticks) (row stop : Rows) (e : Entry) : Prop := ∀ d < 5, ∀ w x y, e.w[d]? = some w →
  e.r.prom[d]? = some x → e.r.stop[d]? = some y → ∀ s, rowCell t row stop (d,e.u) s =
    outs ⟨logTicks w.masked w.parent,logTicks w.plain w.masked⟩ x y s

theorem depths_sound {e : Entry} (h : Matches t row stop e) {ds : List ℕ} (lt : ∀ d ∈ ds, d < 5) {A : Cells}
    {k : List C20 → Bool} (ok : addDepths e ds (slots.map A) k = true) :
    k (slots.map fun s ↦ A s+listCell (fun j ↦ rowCell t row stop j s) (ds.map fun d ↦ (d,e.u))) = true := by
  induction ds generalizing A with
  | nil =>
    have z : (fun s ↦ A s+listCell (fun j ↦ rowCell t row stop j s) (([] : List ℕ).map fun d ↦ (d,e.u))) = A :=
      funext fun s ↦ add_zeroCell _
    rw [z]
    exact ok
  | cons d ds ih =>
    unfold addDepths at ok
    split at ok
    · rename_i w x y ew ex ey
      simp only [addRow,sealCell_eq,force_eq,List.zipWith_map,List.zipWith_self] at ok
      have g := ih (fun d hd ↦ lt d (List.mem_cons_of_mem _ hd)) ok
      have z : (fun s ↦ A s+listCell (fun j ↦ rowCell t row stop j s) ((d :: ds).map fun d ↦ (d,e.u))) =
          fun s ↦ A s+outs ⟨logTicks w.masked w.parent,logTicks w.plain w.masked⟩ x y s+
            listCell (fun j ↦ rowCell t row stop j s) (ds.map fun d ↦ (d,e.u)) := funext fun s ↦ by
        rw [List.map_cons,listCell,h d (lt d List.mem_cons_self) w x y ew ex ey s,add_assocCell]
      rw [z]
      exact g
    exact absurd ok Bool.false_ne_true

theorem go_sound {E : List Entry} (h : ∀ e ∈ E, Matches t row stop e) {A : Cells} {c : List C20}
    (ok : pageGo E (slots.map A) c = true) :
    c = slots.map fun s ↦ A s+listCell (fun j ↦ rowCell t row stop j s) (rowsOf E) := by
  induction E generalizing A with
  | nil =>
    have z : (fun s ↦ A s+listCell (fun j ↦ rowCell t row stop j s) (rowsOf [])) = A :=
      funext fun s ↦ add_zeroCell _
    rw [z]
    exact (of_decide_eq_true ok).symm
  | cons e E ih =>
    have g := ih (fun e he ↦ h e (List.mem_cons_of_mem _ he))
      (depths_sound (h e List.mem_cons_self) (fun _ hd ↦ List.mem_range.mp hd) ok)
    rw [g]
    refine congrArg (fun f ↦ slots.map f) (funext fun s ↦ ?_)
    rw [add_assocCell,← listCell_append]
    rfl

theorem page_cells {E : List Entry} (h : ∀ e ∈ E, Matches t row stop e) {c : List C20}
    (ok : pageOk E c = true) (s : Slot) : listCell (fun j ↦ rowCell t row stop j s) (rowsOf E) = readCells c s := by
  rw [go_sound h ok,read_slots,zero_addCell]
end Sound

/-! ## 4. Distinct labels -/

/-- A number for a label. Nothing is claimed about it: labels with different numbers are different. -/
def key : Forest → ℕ → ℕ
  | .nil, a => 2*a
  | .node c f, a => key f (key c (2*a+1))

def fresh (k : ℕ) : List ℕ → Bool
  | [] => true
  | a :: l => !Nat.beq k a && fresh k l

def distinct : List ℕ → Bool
  | [] => true
  | a :: l => fresh a l && distinct l

def keysOk (E : List Entry) : Bool := distinct (E.map fun e ↦ key e.u 1)

theorem fresh_not_mem {k : ℕ} {l : List ℕ} (h : fresh k l = true) : k ∉ l := by
  induction l with
  | nil => exact List.not_mem_nil
  | cons a l ih =>
    simp only [fresh,Bool.and_eq_true,Bool.not_eq_true'] at h
    intro m
    rcases List.mem_cons.mp m with rfl|m
    · exact absurd h.1 (by simp)
    exact ih h.2 m

theorem distinct_nodup {l : List ℕ} (h : distinct l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    simp only [distinct,Bool.and_eq_true] at h
    exact List.nodup_cons.mpr ⟨fresh_not_mem h.1,ih h.2⟩

theorem keys_nodup {E : List Entry} (h : keysOk E = true) : (E.map Entry.u).Nodup := by
  have n := distinct_nodup h
  rw [show (E.map fun e ↦ key e.u 1) = (E.map Entry.u).map fun u ↦ key u 1 by rw [List.map_map]; rfl] at n
  exact n.of_map

theorem rowsOf_nodup {E : List Entry} (h : (E.map Entry.u).Nodup) : (rowsOf E).Nodup := by
  induction E with
  | nil => exact List.nodup_nil
  | cons e E ih =>
    obtain ⟨n,h⟩ := List.nodup_cons.mp h
    refine List.nodup_append.mpr ⟨?_,ih h,?_⟩
    · exact List.nodup_range.map fun a b g ↦ (Prod.mk.inj g).1
    intro a ha b hb g
    subst g
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨e',he,hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨d',_,g⟩ := List.mem_map.mp hb
    exact n (List.mem_map.mpr ⟨e',he,(Prod.mk.inj g).2⟩)

/-- The labels of a page as a finite set. -/
def labelsOf (E : List Entry) : Finset Forest := (E.map Entry.u).toFinset

theorem rowsOf_finset (E : List Entry) : (rowsOf E).toFinset = Finset.range 5 ×ˢ labelsOf E := by
  ext ⟨d,u⟩
  simp only [rowsOf,labelsOf,List.mem_toFinset,List.mem_flatMap,List.mem_map,List.mem_range,Finset.mem_product,
    Finset.mem_range,Prod.mk.injEq]
  exact ⟨fun ⟨e,he,_,hd,g,k⟩ ↦ ⟨g ▸ hd,e,he,k⟩,fun ⟨hd,e,he,k⟩ ↦ ⟨e,he,d,hd,rfl,k⟩⟩

/-! ## 5. The record of the page -/

/-- The table of a page, in the form of `Growth1324.Lower.Analytic.Slope.Packed.PromotedLine.RecordTables`. -/
def tableOf (E : List Entry) : Arith.Pack.Stored.Table := E.map fun e ↦ (e.u,e.r)

theorem find_entry {E : List Entry} (h : (E.map Entry.u).Nodup) {e : Entry} (he : e ∈ E) :
    find (tableOf E) e.u = some e.r := by
  induction E with
  | nil => exact absurd he List.not_mem_nil
  | cons a E ih =>
    obtain ⟨n,h⟩ := List.nodup_cons.mp h
    change (if a.u = e.u then some a.r else find (tableOf E) e.u) = some e.r
    rcases List.mem_cons.mp he with rfl|m
    · exact ite_eq_left rfl
    have ne : a.u ≠ e.u := fun g ↦ n (g ▸ List.mem_map.mpr ⟨e,m,rfl⟩)
    rw [ite_eq_right ne]
    exact ih h m

/-- The rates of the entries are those of the rate table. A missing rate is refused. -/
def ratesOk (t : Ticks) (E : List Entry) : Bool := E.all fun e ↦ (List.range 5).all fun d ↦
  match e.w[d]? with
  | some w => decide (t true e.u d = w.masked) &&
      (decide (t true (promote e.u) d = w.parent) && decide (t false e.u d = w.plain))
  | none => false

theorem rates_read {t : Ticks} {E : List Entry} (h : ratesOk t E = true) {e : Entry} (he : e ∈ E) {d : ℕ}
    (hd : d < 5) {w : Tick3} (ew : e.w[d]? = some w) :
    fromTicks t d e.u = ⟨logTicks w.masked w.parent,logTicks w.plain w.masked⟩ := by
  have g := List.all_eq_true.mp (List.all_eq_true.mp h e he) d (List.mem_range.mpr hd)
  simp only [ew,Bool.and_eq_true,decide_eq_true_eq] at g
  rw [fromTicks,g.1,g.2.1,g.2.2]

/-- THE PAGE RECORD for the rows of the table of this page, from three Booleans. -/
theorem sheet_facts {t : Ticks} {E : List Entry} {c : List C20} (keys : keysOk E = true) (rates : ratesOk t E = true)
    (sums : pageOk E c = true) :
    PageFacts t (rowOf (tableOf E)) (stopOf (tableOf E)) (Finset.range 5 ×ˢ labelsOf E) (readCells c) := by
  have n := keys_nodup keys
  refine pageOfList (rowsOf_nodup n) (rowsOf_finset E) (page_cells (fun e he d hd w x y ew ex ey s ↦ ?_) sums)
  have a : rowOf (tableOf E) d e.u = x.jets := by simp only [rowOf,find_entry n he,Arith.Pack.Stored.pick,ex]
  have b : stopOf (tableOf E) d e.u = y.jets := by simp only [stopOf,find_entry n he,Arith.Pack.Stored.pick,ey]
  cases s <;> simp only [rowCell,outs,a,b,rates_read rates he hd ew]

end
end Domino.Motif.Eight.Trajectory.SlopePage
