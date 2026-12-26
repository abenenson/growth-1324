module

public import Growth1324.Lower.Analytic.Slope.Packed.PromotedLine.LabelRecord
public import Growth1324.Lower.Analytic.Slope.Packed.PromotedLine.BlockTests
public import Growth1324.Lower.Analytic.Slope.Packed.Line.ConstantTests
public import Growth1324.Lower.Analytic.Slope.Packed.Line.EmptyLabelTests
public import Growth1324.Lower.Analytic.Slope.Rows.SiteConstants

/-! # Tables of records, for the constants of the evaluator

`line_blocks` discharges the two promoted blocks and `line_data` the constants of the
line. Two premises are left to the caller: `PackLaws` and `EnvSites`, the constants of the three anchor sites. A table lists labels
with their records.
A label without a record reads dark rows, with unset value and slope flags, and `covered` is false for it. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack.Stored
open Det Forest
open Trajectory (SJet actual axisLine eventSource TermFacts termsOf rowSix)
open Checker.Direct.Cuts (nodes)
noncomputable section
set_option maxRecDepth 4096

/-! ## 1. The constants -/

/-- Both promoted blocks at the line, from the Booleans of `Growth1324.Lower.Analytic.Slope.Packed.PromotedLine.BlockTests`. -/
theorem line_blocks (P : PackLaws) : LineBlocks env := by
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp line_pivots
  exact ⟨lineBlk_of P prom_safe p none_cols none_rest,lineBlk_of P prom_safe q some_cols some_rest⟩

/-- THE PREMISE ABOUT THE CONSTANTS. The first five conditions belong to the recursion. The last one is the undepthed
promoted block at the zero of the undepthed divisor. The line enters through shared test keys. `open_env` in
`Growth1324.Lower.Analytic.Slope.Sum.Chunks.TurnConstants` proves this statement. -/
def EnvSites : Prop := ∃ S : Sites, S.n = 19 ∧ S.nf = 19 ∧ siteDiv none τ S.f = 0 ∧ EnvRel S env ∧ NilsRel S env ∧
  BlkRel 19 S.f env.f.none

/-- The line data follow from `PackLaws` and `EnvSites`. -/
theorem line_data (P : PackLaws) (C : EnvSites) : LineData env := by
  obtain ⟨S,n,_,_,H,N,_⟩ := C
  have t := line_tests
  have r := line_rest
  simp only [Bool.and_eq_true] at t r
  have L : LineEnv env := line_env (E := env) P line_safe line_len line_base t.1 t.2 r.1 r.2
  exact ⟨S,n,H,N,L,LineNil.nils_ready P n H L line_safe line_red line_in line_nils⟩

/-- Every anchor of a prefix. -/
theorem mark_env (P : PackLaws) (C : EnvSites) : MarkLaw env 18 := by
  obtain ⟨S,n,nf,zero,H,_,B⟩ := C
  exact mark_law P H zero (nf.symm ▸ B) (by omega) (by omega)
/-- Given the packed laws and site data, an accepted record for a label of at most 18 nodes certifies a nonempty label and its record facts. -/
theorem env_sound (P : PackLaws) (C : EnvSites) {u : Forest} (le : nodes u ≤ 18) {r : Rec}
    (ok : recOk env u r = true) : u ≠ .nil ∧ RecFacts u r :=
  rec_sound P (line_data P C) (line_blocks P) (mark_env P C) le ok

/-! ## 2. Tables -/

abbrev Table := List (Forest × Rec)

/-- The record of a label, if there is one. -/
def find : Table → Forest → Option Rec
  | [], _ => none
  | e :: T, u => if e.1 = u then some e.2 else find T u

theorem find_mem {T : Table} {u : Forest} {r : Rec} (h : find T u = some r) : (u,r) ∈ T := by
  induction T with
  | nil => exact absurd h (by simp [find])
  | cons e T ih =>
    unfold find at h
    split at h
    · rename_i q
      cases q
      cases h
      exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (ih h)

def covered (T : Table) (us : List Forest) : Bool := us.all fun u ↦ (find T u).isSome

/-- What the records of a table prove. It is built one label at a time, or by joining tables. -/
def TableFacts (T : Table) : Prop := ∀ e ∈ T, RecFacts e.1 e.2

theorem TableFacts.nil : TableFacts [] := fun _ h ↦ absurd h List.not_mem_nil

theorem TableFacts.cons {u : Forest} {r : Rec} {T : Table} (h : RecFacts u r) (t : TableFacts T) :
    TableFacts ((u,r) :: T) := fun e he ↦ by
  rcases List.mem_cons.mp he with rfl|he
  · exact h
  exact t e he

theorem TableFacts.append {T U : Table} (t : TableFacts T) (h : TableFacts U) : TableFacts (T++U) :=
  fun e he ↦ (List.mem_append.mp he).elim (t e) (h e)

def dark : Vec (SJet (12+8)) := Row.jets ⟨⟨darkC,darkC,darkC,darkC,darkC,darkC⟩,⟨darkC,darkC,darkC,darkC,darkC,darkC⟩⟩

/-- Row `d` of a list, dark when it is missing. -/
def pick (l : List Row) (d : ℕ) : Vec (SJet (12+8)) :=
  match l[d]? with
  | some x => x.jets
  | none => dark

/-- The promoted and the stopped rows of a table, as families of rows. -/
def rowOf (T : Table) : ℕ → Forest → Vec (SJet (12+8)) := fun d u ↦
  match find T u with
  | some r => pick r.prom d
  | none => dark

def stopOf (T : Table) : ℕ → Forest → Vec (SJet (12+8)) := fun d u ↦
  match find T u with
  | some r => pick r.stop d
  | none => dark

section Use
variable {T : Table} (h : TableFacts T) {us : List Forest} (c : covered T us = true)
include h c

/-- THE PROMOTED ROWS OF A TABLE: the premise `rowFacts` of `rising_of_rows` for the labels `us`. -/
theorem prom_table : ∀ d < 5, ∀ u ∈ us,
    TermFacts (termsOf (rowOf T d u)) fun y ↦ Eight.pack (rowSix 0 (axisLine y) d u) := by
  intro d hd u hu
  obtain ⟨r,e⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp c u hu)
  obtain ⟨x,ex,f⟩ := (h _ (find_mem e)).prom d hd
  simpa only [rowOf,e,pick,ex] using f

/-- The premise `stoppedFacts` of `rising_of_rows` for the labels `us`. -/
theorem stop_table : ∀ d < 5, ∀ u ∈ us, TermFacts (termsOf (stopOf T d u)) (eventSource false u d) := by
  intro d hd u hu
  obtain ⟨r,e⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp c u hu)
  obtain ⟨x,ex,f⟩ := (h _ (find_mem e)).stop d hd
  simpa only [stopOf,e,pick,ex] using f
end Use

end
end Domino.Motif.Eight.Arith.Pack.Stored
