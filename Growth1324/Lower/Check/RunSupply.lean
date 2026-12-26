module

public import Growth1324.Lower.Finite.Runs.AllCuts
public import Growth1324.Lower.Finite.Runs.AllPlaces
public import Growth1324.Lower.Finite.Bills.SameCopies
public import Growth1324.Lower.Check.SharedInputs

/-! # The boxes of the runs, the ends of the stored cuts and the kept sums

`supply` is the whole of `LowerTop.RunSupply` for the common tables, without a premise.

* `shelf_ok` checks the 14,743 stored boxes against bounds from the root box and the intervals used by each row.
* The ends of the 308,705 cuts are those of the bill store, unchanged. Each cut contains the box of its run (`paths`).
* The kept sums are the 60,000 stored ones, unchanged. A code that is no label of the menu reads zero (`keep_off`), and
  the bound `low` covers it too. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.Bind.KeepStore
open Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
open Assembly (picksOf)
open Rule (widths)
open Rule.Real (menu label)
noncomputable section

/-! ## The ends of the cuts -/

/-- For any table with the rows of the bill store. The sheet stays a variable, so that nothing unfolds it. -/
private theorem paths_of {u v : ℕ} {other : ℕ → Ticks.Cell}
    (h : Ticks.RangeLaw (10^16) 11125177934813463 11267831542479283 Ticks.Real.frame other 0 59649 u v)
    (same : ∀ i < 59649, other i = BillTest.Store.cell i) (keep : Code → ℤ) :
    PathLaw shelf.read (picksOf (Ticks.sheetOf Ticks.Real.law h)) (LowerTop.runs keep) := by
  rw [BillTest.Store.sheet_same h same]
  exact store_paths Ticks.Real.law (BillTest.Store.copy_law h same) (depth := 16) (by decide) BillTest.Store.named
    (BillTest.Store.store_agrees (BillTest.Store.copy_law h same) keep) cuts_ok

/-- **Each stored cut contains the box of its run.** -/
theorem paths (keep : Code → ℤ) : PathLaw shelf.read (picksOf Ticks.Full.sheet) (LowerTop.runs keep) :=
  paths_of Ticks.Full.table_law Rule.Real.same_cell keep

/-! ## The kept sums -/

/-- **Each kept sum is a lower bound**, at every code. -/
theorem low (p : Code) : tick (keepZ rack.read p) ≤ coefficient Join.grid root8 p :=
  keep_sound (h := params) Bind.root_ok (root_valid root_ok Bind.root_ok) (fun _ _ x ↦ Shelf.found shelf_ok x)
    (fun _ _ x ↦ Rack.found rack_ok x) p

theorem root_read : rack.read [] = some 1125177934813463 :=
  Bank.rack_read ⟨Nat.zero_le _,by simp⟩ (by decide +kernel : kept.seek (mark []) = some 1125177934813463)

/-- **The input `RunSupply` at the common tables.** -/
def supply : LowerTop.RunSupply where
  params := params
  grid := rfl
  depth := 48
  box := root_ok
  shelf := shelf
  boxes := shelf_ok
  keep := keepZ rack.read
  paths := paths _
  low := low
  stored := places_ok.pos
  root := by rw [keepZ,root_read]; rfl

/-! ## Codes that no label has -/

/-- The codes of a table. -/
def Bank.codes : Bank → List Code
  | .leaf x _ => [codeAt x]
  | .fork _ a b => a.codes++b.codes

/-- The number of records. -/
def Bank.count : Bank → ℕ
  | .leaf _ _ => 1
  | .fork _ a b => Nat.add a.count b.count

theorem Bank.codes_length (t : Bank) : t.codes.length = t.count := by
  induction t with
  | leaf x w => rfl
  | fork x a b ha hb => rw [codes,List.length_append,ha,hb]; rfl

theorem Bank.rack_mem {t : Bank} {p : Code} {k c : ℕ} (h : t.rack.find p k = some c) : p ∈ t.codes := by
  induction t with
  | leaf x w =>
    simp only [rack,Rack.find,beq_iff_eq,Option.ite_none_right_eq_some] at h
    rw [codes,h.1]
    exact List.mem_singleton_self p
  | fork x a b ha hb =>
    rw [rack,Rack.find] at h
    rw [codes,List.mem_append]
    split at h
    · exact .inl (ha h)
    · exact .inr (hb h)

theorem kept_count : kept.count = 60000 := by decide +kernel

/-- The stored kept sums are those of the labels: there are 60,000 records, and each of the 60,000 labels has one. -/
theorem kept_label {p : Code} {c : ℕ} (h : rack.read p = some c) : ∃ i < 60000, widths (label i) = p := by
  have inj : Set.InjOn (fun i ↦ widths (label i)) (Finset.range 60000) := by
    intro i hi j hj e
    have a : Rule.Real.names.find (widths (label i)) = some i := Rule.Real.label_found (Finset.mem_range.mp hi)
    have b : Rule.Real.names.find (widths (label j)) = some j := Rule.Real.label_found (Finset.mem_range.mp hj)
    exact Option.some.inj (a.symm.trans ((congrArg Rule.Real.names.find e).trans b))
  have sub : (Finset.range 60000).image (fun i ↦ widths (label i)) ⊆ kept.codes.toFinset := by
    intro q hq
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨c,hc,_⟩ := places_ok.label (Nat.zero_le i) (by simpa using hi) (Finset.mem_range.mp hi)
    exact List.mem_toFinset.mpr (Bank.rack_mem hc)
  have card : kept.codes.toFinset.card ≤ ((Finset.range 60000).image fun i ↦ widths (label i)).card := by
    rw [Finset.card_image_of_injOn inj,Finset.card_range]
    exact (List.toFinset_card_le _).trans (by rw [Bank.codes_length,kept_count])
  have all := Finset.eq_of_subset_of_card_le sub card
  have mem : p ∈ kept.codes.toFinset := List.mem_toFinset.mpr (Bank.rack_mem h)
  rw [← all] at mem
  obtain ⟨i,hi,e⟩ := Finset.mem_image.mp mem
  exact ⟨i,Finset.mem_range.mp hi,e⟩

/-- **A code that no label of the menu has reads zero.** -/
theorem keep_off {p : Code} (off : ∀ f ∈ menu.labels, widths f ≠ p) : supply.keep p = 0 := by
  change keepZ rack.read p = 0
  cases e : rack.read p with
  | none => rw [keepZ,e]; rfl
  | some c =>
    obtain ⟨i,hi,same⟩ := kept_label e
    exact absurd same (off _ (Rule.Real.label_mem hi))

end
end Domino.Motif.Bind.KeepStore
