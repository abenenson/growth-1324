module

public import Growth1324.Lower.Finite.Copies.Stored.LabelRecords
public import Tests.Lower.Copies.ScaledPrices

/-! # Controls for the bound records

Accepted and refused cases for the empty source, the floor after every step,
the two numberings of the gaps, the order of the records, the source index and
the site amounts. Some refusals change just one field of an accepted record.
The last section runs one sheet through the assignment.
-/
@[expose] public section
namespace Domino.Checker.Direct.Cuts.Copy.BindingControls
open Forest Jump Jump.Prices Controls
noncomputable section

/-! ### The empty source -/

/-- One empty source whose test holds with equality. -/
def lone : Prices Unit :=
  tight 4500000000000000000000000 1500000000000000000000000 (fun _ ↦ []) fun _ ↦ whole_nil

/-- The label `[0,2]`, one deletion, and the empty source below it. -/
def onEmpty (_ : Unit) : GapStep.Copy lone.code :=
  ⟨[0,2],[1],(),⟨rfl,rfl⟩,⟨⟨by decide,by decide⟩,trivial⟩,.inl rfl⟩

abbrev labelCoded : Prices Unit := (ofPaths toy toy_floors lone onEmpty).prices

/-- The same budgets and scores with the source's code in the table. -/
def sourceCoded : Prices Unit :=
  { labelCoded with
    code := fun a ↦ lone.code (onEmpty a).index
    complete := fun a ↦ lone.complete (onEmpty a).index }

theorem lone_budget : labelCoded.budget () = 2 := by
  change (floors 10 15 20 10 [0,2] [1] : ℝ) / (10:ℕ) * 1 = 2
  rw [show floors 10 15 20 10 [0,2] [1] = 20 by decide]
  norm_num

/-- With the label's code the price test holds, `[0,2]` is served and `[1]` is not. -/
theorem label_code_accepted :
    labelCoded.Checked (rate 4500000000000000000000000)
        (den 4500000000000000000000000 1500000000000000000000000) ∧
      labelCoded.Assigned [0,2] () ∧ ¬ labelCoded.Assigned [1] () := by
  refine ⟨ofPaths_checked toy toy_floors lone onEmpty (tight_checked toy _ _),
    ofPaths_assigned toy toy_floors lone onEmpty (),fun h ↦ ?_⟩
  have t := (assigned_iff toy toy_floors onEmpty (a := ()) (by decide)).mp h
  exact absurd t.2.len (by decide)

/-- **The source's code is refused.** The scaled copy would then be assigned to
every code, and its own test fails. -/
theorem source_code_refused :
    (∀ p, sourceCoded.Assigned p ()) ∧
      ¬ sourceCoded.Checked (rate 4500000000000000000000000)
        (den 4500000000000000000000000 1500000000000000000000000) := by
  refine ⟨fun _ ↦ .inl rfl,fun h ↦ ?_⟩
  have t := h () ()
  have e := tight_test toy (fun _ : Unit ↦ []) (fun _ ↦ whole_nil) () ()
  have pos := paired_pos toy [] []
  change labelCoded.budget () * labelCoded.budget () * _ ≤ _ at t
  rw [lone_budget] at t
  change 1*1*_ = _ at e
  rw [one_mul,one_mul] at e
  change 2*2*Real.exp ((tight 4500000000000000000000000 1500000000000000000000000
    (fun _ : Unit ↦ []) fun _ ↦ whole_nil).score () ()) ≤ paired _ _ [] [] at t
  rw [e] at t
  linarith

theorem empty_source_unguarded : ¬ Guard (onEmpty ()) := fun h ↦ h.source rfl

/-- An empty shape cannot carry a deletion. -/
theorem empty_shape_refused (k : ℕ) (ks : List ℕ) : ¬ GapStep.legal [] (k::ks) :=
  fun h ↦ Nat.not_lt_zero _ h.1.2

/-! ### The floor after every step -/

/-- Scale ten with step integers 13 and 14, below the true factors 3/2 and 2. -/
theorem step_floors : Floors 1500000000000000000000000 10 13 14 := by
  refine ⟨by norm_num,?_,?_⟩
  · rw [toy_low]
    norm_num
  · rw [toy_high]
    norm_num

/-- Two orders with the same mask and the same source. The products of the step
integers agree, the floors after every step do not, and one floor at the end
hides the difference. -/
theorem order_values :
    erases [0,0,0,2,0,6] [5,3,1] = [0,1,3] ∧ erases [0,0,0,2,0,6] [5,1,2] = [0,1,3] ∧
      word 13 14 [0,0,0,2,0,6] [5,3,1] = 2548 ∧ word 13 14 [0,0,0,2,0,6] [5,1,2] = 2548 ∧
      floors 10 13 14 10 [0,0,0,2,0,6] [5,3,1] = 24 ∧
      floors 10 13 14 10 [0,0,0,2,0,6] [5,1,2] = 25 ∧ 10*2548/10^3 = 25 := by decide

theorem steps_accepted :
    (⟨[0,0,0,2,0,6],0,[5,3,1],[0,2,4,6],24⟩ : Line).Good 10 13 14 [[0,1,3]] ∧
      (⟨[0,0,0,2,0,6],0,[5,1,3],[0,2,4,6],25⟩ : Line).Good 10 13 14 [[0,1,3]] := by decide

/-- The single floor, and the integer of the other order, are both refused. -/
theorem single_floor_refused :
    ¬ (⟨[0,0,0,2,0,6],0,[5,3,1],[0,2,4,6],25⟩ : Line).Good 10 13 14 [[0,1,3]] ∧
      ¬ (⟨[0,0,0,2,0,6],0,[5,1,3],[0,2,4,6],24⟩ : Line).Good 10 13 14 [[0,1,3]] := by decide

/-! ### Original and current numbers -/

theorem renumbered : current [] [1,2] = [1,1] ∧ current [] [2,1] = [2,1] ∧
    current [] [5,1,3] = [5,1,2] ∧ current [] [5,3,1] = [5,3,1] := by decide

/-- Gaps 1 and 2 are deleted, in that order, and 0, 3 and 4 are kept. -/
theorem original_accepted :
    (⟨[0,0,0,4],0,[1,2],[0,3,4],22⟩ : Line).Good 10 15 20 [[0,2]] := by decide

/-- Read as current numbers the same list is still a path to the same source.
Both the kept gaps and the factor distinguish the two readings. -/
theorem raw_numbers :
    inner [0,0,0,4] [1,2] = true ∧ erases [0,0,0,4] [1,2] = erases [0,0,0,4] [1,1] ∧
      names [0,0,0,4] [1,1] = [0,3,4] ∧ names [0,0,0,4] [1,2] = [0,2,4] ∧
      floors 10 15 20 10 [0,0,0,4] [1,1] = 22 ∧ floors 10 15 20 10 [0,0,0,4] [1,2] = 30 := by
  decide

theorem raw_numbers_refused :
    ¬ (⟨[0,0,0,4],0,[1,2],[0,3,4],30⟩ : Line).Good 10 15 20 [[0,2]] ∧
      ¬ (⟨[0,0,0,4],0,[1,3],[0,3,4],30⟩ : Line).Good 10 15 20 [[0,2]] := by decide

/-- The label alone does not fix the factor, and neither does its mask. -/
theorem masks_accepted :
    (⟨[0,0,3],0,[1],[0,2,3],15⟩ : Line).Good 10 15 20 [[0,2]] ∧
      (⟨[0,0,3],0,[2],[0,1,3],20⟩ : Line).Good 10 15 20 [[0,2]] ∧
      (⟨[0,0,3],0,[1,2],[0,3],30⟩ : Line).Good 10 15 20 [[1]] ∧
      (⟨[0,0,3],0,[2,1],[0,3],40⟩ : Line).Good 10 15 20 [[1]] := by decide

theorem masks_refused :
    ¬ (⟨[0,0,3],0,[1],[0,1,3],15⟩ : Line).Good 10 15 20 [[0,2]] ∧
      ¬ (⟨[0,0,3],0,[1],[0,2,3],20⟩ : Line).Good 10 15 20 [[0,2]] ∧
      ¬ (⟨[0,0,3],0,[1,2],[0,3],40⟩ : Line).Good 10 15 20 [[1]] := by decide

/-- Gap zero, the last gap and a repeated gap are not deletions. -/
theorem ends_refused :
    ¬ (⟨[0,1,2,4],0,[0],[1,2,3,4],20⟩ : Line).Good 10 15 20 [[1,2,3]] ∧
      ¬ (⟨[0,2],0,[2],[0,1],20⟩ : Line).Good 10 15 20 [[1]] ∧
      ¬ (⟨[0,0,3],0,[1,1],[0,3],30⟩ : Line).Good 10 15 20 [[1]] := by decide

/-! ### Labels, sources and the order of the records -/

/-- Two labels with one source and different factors. -/
def pair : List Line := [⟨[0,0,1,4],0,[1],[0,2,3,4],15⟩,⟨[0,1,2,4],0,[1],[0,2,3,4],20⟩]

def sheet : Sheet 10 15 20 [[0,1,3]] := ⟨pair,by decide,by decide⟩

/-- The same records in the other order. -/
def turned : Sheet 10 15 20 [[0,1,3]] := ⟨pair.reverse,by decide,by decide⟩

/-- Row zero changes, and the record for `[0,0,1,4]` moves from zero to one unchanged. -/
theorem order_accepted :
    sheet.rows[0]? ≠ turned.rows[0]? ∧
      sheet.pick [0,0,1,4] = some (some ⟨0,by decide⟩) ∧
      turned.pick [0,0,1,4] = some (some ⟨1,by decide⟩) ∧
      sheet.rows[0]? = turned.rows[1]? := by decide

/-- Exchanging the factors alone keeps the list of factors, and both records
then fail. -/
theorem swapped_refused :
    ([15,20] : List ℕ).Perm [20,15] ∧
      ¬ (⟨[0,0,1,4],0,[1],[0,2,3,4],20⟩ : Line).Good 10 15 20 [[0,1,3]] ∧
      ¬ (⟨[0,1,2,4],0,[1],[0,2,3,4],15⟩ : Line).Good 10 15 20 [[0,1,3]] := by decide

/-- A label without a record, and a label recorded twice. -/
theorem lookup_controls : sheet.pick [0,1,3] = none ∧
    ¬ (List.map Line.label [⟨[0,0,3],0,[1],[0,2,3],15⟩,⟨[0,0,3],0,[2],[0,1,3],20⟩]).Nodup := by
  decide

/-- A record with its source number left out. -/
def unsourced (e : Line) := (e.label,e.order,e.kept,e.tick)

/-- **The source index has to be recorded.** These two records pass and agree in
everything else. -/
theorem source_index_needed :
    (⟨[1,2],0,[],[0,1,2],10⟩ : Line).Good 10 15 20 [[0,2],[1,2]] ∧
      (⟨[1,2],1,[],[0,1,2],10⟩ : Line).Good 10 15 20 [[0,2],[1,2]] ∧
      unsourced ⟨[1,2],0,[],[0,1,2],10⟩ = unsourced ⟨[1,2],1,[],[0,1,2],10⟩ := by decide

/-- Too wide a source, an index outside the list, an empty source and an empty
label. -/
theorem sources_refused :
    ¬ (⟨[0,2],1,[],[0,1,2],10⟩ : Line).Good 10 15 20 [[0,2],[1,2]] ∧
      ¬ (⟨[0,2],2,[],[0,1,2],10⟩ : Line).Good 10 15 20 [[0,2],[1,2]] ∧
      ¬ (⟨[1],0,[],[0,1],10⟩ : Line).Good 10 15 20 [[],[1]] ∧
      ¬ (⟨[],0,[],[0],10⟩ : Line).Good 10 15 20 [[],[1]] := by decide

/-- Sorting the sources without the records moves the index to another code. -/
theorem sources_reordered_refused :
    (⟨[0,2],0,[],[0,1,2],10⟩ : Line).Good 10 15 20 [[0,2],[1,2]] ∧
      ¬ (⟨[0,2],0,[],[0,1,2],10⟩ : Line).Good 10 15 20 [[1,2],[0,2]] := by decide

/-! ### Site amounts -/

/-- Two labels copied from `[0,2]`, with step integers 13 and 14. -/
def twoCopies : Sheet 10 13 14 [[],[0,2]] :=
  ⟨[⟨[0,0,3],1,[1],[0,2,3],13⟩,⟨[0,1,3],1,[1],[0,2,3],14⟩],by decide,by decide⟩

def twoSources (i : Fin ([[],[0,2]] : List Code).length) : Code :=
  ([[],[0,2]] : List Code).getD i []

theorem twoSources_whole : ∀ i, Whole (twoSources i) := by decide

abbrev twoPrices : Prices (Fin ([[],[0,2]] : List Code).length) :=
  tight 4500000000000000000000000 1500000000000000000000000 twoSources twoSources_whole

/-- Source bills 13 on scale ten, allowed by a site weight 2. -/
def twoSites := twoCopies.sites toy step_floors (b := twoPrices) (fun _ ↦ rfl) ⟨0,by decide⟩ rfl
  (fun _ ↦ 13) (fun _ ↦ 2) (fun _ ↦ by
    change ((13:ℕ):ℝ) / (10:ℕ) ≤ 1*2
    norm_num)

/-- **Positive control.** The seed pays its source bill, and the two copies of
one source pay 16 and 18. -/
theorem copy_amounts : twoSites.amount none = 13/10 ∧
    twoSites.amount (some ⟨0,by decide⟩) = 16/10 ∧
      twoSites.amount (some ⟨1,by decide⟩) = 18/10 := by
  refine ⟨(twoCopies.site_seed toy step_floors (b := twoPrices) (fun _ ↦ rfl) _ rfl _ _ _).trans ?_,
    (twoCopies.site_amount toy step_floors (b := twoPrices) (fun _ ↦ rfl) _ rfl _ _ _
      ⟨0,by decide⟩).trans ?_,
    (twoCopies.site_amount toy step_floors (b := twoPrices) (fun _ ↦ rfl) _ rfl _ _ _
      ⟨1,by decide⟩).trans ?_⟩
  · norm_num
  · change ((13*13/10 : ℕ):ℝ) / (10:ℕ) = 16/10
    norm_num
  · change ((13*14/10 : ℕ):ℝ) / (10:ℕ) = 18/10
    norm_num

/-- One source bill 13, two copies, and no common weight that returns both. The
weight belongs to the copy. -/
theorem source_weight_refused : ¬ ∃ w : ℝ,
    Copy.factor 10 13 14 [0,0,3] [1] * w = (scaled 10 13 14 13 [0,0,3] [1] : ℝ)/10 ∧
      Copy.factor 10 13 14 [0,1,3] [1] * w = (scaled 10 13 14 13 [0,1,3] [1] : ℝ)/10 := by
  rintro ⟨w,a,c⟩
  rw [Copy.factor,show floors 10 13 14 10 [0,0,3] [1] = 13 by decide,
    show scaled 10 13 14 13 [0,0,3] [1] = 16 by decide] at a
  rw [Copy.factor,show floors 10 13 14 10 [0,1,3] [1] = 14 by decide,
    show scaled 10 13 14 13 [0,1,3] [1] = 18 by decide] at c
  push_cast at a c
  linarith

/-- A site amount rounded up exceeds what the copy may pay. Rounded down it fits. -/
theorem raised_amount_refused :
    ¬ ((9:ℕ):ℝ)/10 ≤ Copy.factor 10 13 14 [0,1,3] [1] * (6/10) ∧
      (scaled 10 13 14 6 [0,1,3] [1] : ℝ)/10 ≤ Copy.factor 10 13 14 [0,1,3] [1] * (6/10) := by
  rw [Copy.factor,show floors 10 13 14 10 [0,1,3] [1] = 14 by decide,
    show scaled 10 13 14 6 [0,1,3] [1] = 8 by decide]
  constructor <;> norm_num

/-- The source bill is rounded first, then the factor. The other order gives
another integer. -/
theorem bill_first : scaled 10 13 14 (17*9/10) [0,1,3] [1] = 21 ∧ 17*14/10*9/10 = 20 := by
  decide

/-! ### One sheet through the assignment -/

/-- All forests with at most two vertices. -/
def small : Motif.Menu where
  labels := {.nil,.node .nil .nil,.node (.node .nil .nil) .nil,.node .nil (.node .nil .nil)}
  empty := by decide
  singleton := by decide
  closed := by decide
  internal := by decide

def threeCopies : Sheet 10 15 20 [[],[1]] :=
  ⟨[⟨[1],1,[],[0,1],10⟩,⟨[0,2],1,[1],[0,2],20⟩,⟨[1,2],1,[1],[0,2],20⟩],by decide,by decide⟩

/-- Every label on the sheet is the code of a forest of the menu. -/
theorem small_menu : ∀ e ∈ threeCopies.rows, ∃ f ∈ small.labels, Motif.digits f = e.label := by
  decide

/-- A code outside the menu is noticed. -/
theorem outside_menu : ¬ ∃ f ∈ small.labels, Motif.digits f = [0,0,3] := by decide

def sources (i : Fin ([[],[1]] : List Code).length) : Code := ([[],[1]] : List Code).getD i []

theorem sources_whole : ∀ i, Whole (sources i) := by decide

abbrev base : Prices (Fin ([[],[1]] : List Code).length) :=
  tight 4500000000000000000000000 1500000000000000000000000 sources sources_whole

abbrev bound : Copies 1500000000000000000000000 base (Option (Fin threeCopies.rows.length)) :=
  threeCopies.table toy toy_floors (b := base) (fun _ ↦ rfl) ⟨0,by decide⟩ rfl

/-- **Positive control.** The sheet gives an assignment. The seed keeps
budget one, the copy at `[0,2]` has budget two, and all rows are paid. -/
theorem sheet_accepted : ∃ A : Motif.Assignment small bound.prices,
    A.seed = none ∧ bound.prices.budget none = 1 ∧
      A.pick [0,2] = some (some ⟨1,by decide⟩) ∧
      bound.prices.budget (some ⟨1,by decide⟩) = 2 ∧ A.pick [0,0,3] = none ∧
      ∀ p q, bound.prices.charge
        (A.table (rate 4500000000000000000000000)
          (den 4500000000000000000000000 1500000000000000000000000) p)
        (A.table (rate 4500000000000000000000000)
          (den 4500000000000000000000000 1500000000000000000000000) q) ≤
        paired (rate 4500000000000000000000000)
          (den 4500000000000000000000000 1500000000000000000000000) p q := by
  refine ⟨threeCopies.assignment toy toy_floors (b := base) (fun _ ↦ rfl) ⟨0,by decide⟩ rfl
    zero_lt_one ⟨by decide,by decide⟩ small_menu fun _ _ ↦ zero_lt_one,rfl,?_,?_,?_,?_,?_⟩
  · exact threeCopies.seed_budget toy toy_floors (b := base) (fun _ ↦ rfl) ⟨0,by decide⟩ rfl
  · exact threeCopies.pick_row ⟨1,by decide⟩
  · refine (threeCopies.table_budget toy toy_floors (b := base) (fun _ ↦ rfl) ⟨0,by decide⟩ rfl
      ⟨1,by decide⟩).trans ?_
    change ((20:ℕ):ℝ) / (10:ℕ) * 1 = 2
    norm_num
  · exact threeCopies.pick_none (p := [0,0,3]) (by decide)
  · exact threeCopies.assignment_pays toy toy_floors (b := base) (fun _ ↦ rfl) ⟨0,by decide⟩ rfl
      zero_lt_one ⟨by decide,by decide⟩ small_menu (fun _ _ ↦ zero_lt_one) (tight_checked toy _ _)

end
end Domino.Checker.Direct.Cuts.Copy.BindingControls
