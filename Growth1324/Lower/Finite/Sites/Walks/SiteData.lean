module

public import Growth1324.Lower.Finite.Sites.Walks.RecordTests
public import Growth1324.Lower.Finite.Sites.Walks.Charges
public import Growth1324.Lower.Finite.Bills.SameCopies
public import Growth1324.Lower.Finite.Sources.AllPayments

/-! # The tests of all eighty sites, for one family of site data

`D` is one family of site data for the 2,400 sources. The columns that only a site has are the lanes of the packed
words. Points, exponents, discounts and bills are filled in from the shared stores, so `D` is `BillTest.Store.siteOf`
over `SourceMarks.drawn` (`D_siteOf`).

`tests_all` gives six premises of `finite80_of_parts` for this `D` in their own words: `start`, `first`, `safe`, `rows`,
`falls` and `walks`. No premise about reading is left, and the charges of the walks are the bills that `D` holds
(`dues_all`). The one table that comes from elsewhere is that of the kept sums. Any table does that has the shared
number `keep` at each label, and `sums` is one. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data
open Finset Checker Checker.Direct Checker.Direct.Cuts
open Domino.Motif.Bind.Rule.Real
open Ticks.Real (ps)
open Ticks.Full (table table_law picks)
open BillTest (runsOf)
noncomputable section

/-- **The record of site `a`.** -/
def record (a : Fin 80) : SiteRecord index 14743 ps.length where
  chain := ⟨BillTest.Real.chainAt a.val,11125177934813463,fun d ↦ (lane 192 (z d) a.val : ℕ)⟩
  exact := full.slackBook 60000 false a.val
  masked := full.slackBook 60000 true a.val
  kept := full.keptBook 14743 a.val
  power := 49
  point i := SourceMarks.entry (SourceMarks.Full.point a) i.val
  expo i := SourceMarks.entry (SourceMarks.Full.expo a) i.val
  discount i := ((BillTest.Store.lanes.site a).discount i.val).getD 0
  bills := (BillTest.Store.lanes.site a).table BillTest.Store.index
  exact_ok := Store.slackBook_ok full_ok false a.val
  masked_ok := Store.slackBook_ok full_ok true a.val
  kept_ok := Store.keptBook_ok full_ok a.val

/-- **The site data of all eighty sites.** -/
def D (a : Fin 80) : Assembly.SiteData ps.length := (record a).data place

/-- They are the site data that the stored bills and the stored sources fill in. -/
theorem D_siteOf (a : Fin 80) : D a = BillTest.Store.siteOf (fun a ↦ SourceMarks.drawn (D a) 49 a
    SiteWords.Real.fees.get (SourceMarks.Full.point a) (SourceMarks.Full.expo a))
      (fun a d ↦ (lane 192 (z d) a.val : ℕ)) a := rfl

/-- The bills and the discounts of `D` are those of the bill store. -/
theorem D_holds (a : Fin 80) : Assembly.Holds BillTest.Store.index (BillTest.Store.lanes.site a) (D a) :=
  Assembly.fill_holds (D a) _ _

/-- The records by number. -/
def nth (i : ℕ) : SiteRecord index 14743 ps.length := record ⟨i%80,Nat.mod_lt _ (by norm_num)⟩

theorem nth_val (a : Fin 80) : nth a.val = record a := congrArg record (Fin.ext (Nat.mod_eq_of_lt a.2))

theorem lane_nth : Lane nth where
  a _ hi := congrArg BillTest.Real.chainAt (Nat.mod_eq_of_lt hi)
  b _ _ := rfl
  z _ hi d := congrArg (fun i ↦ ((lane 192 (z d) i : ℕ) : ℤ)) (Nat.mod_eq_of_lt hi)
  exact _ hi := congrArg (full.slackBook 60000 false) (Nat.mod_eq_of_lt hi)
  masked _ hi := congrArg (full.slackBook 60000 true) (Nat.mod_eq_of_lt hi)
  kept _ hi := congrArg (full.keptBook 14743) (Nat.mod_eq_of_lt hi)

/-! ## The charges are the bills -/

/-- **The charges of the packed walks are the bills that `D` holds.** At a paid label the walk adds the lower bill of
`D` to the kept sum, and at any other label nothing. -/
theorem dues_all (a : Fin 80) {K : Code → ℤ} (kept : ∀ i < 60000, (keep i : ℤ) = K (widths (label i))) :
    Dues label 60000 widths picks.paid (runsOf BillTest.Store.index BillTest.Store.rows K) (D a).bills
      (fun i ↦ (keep i : ℤ)) fun i ↦ (ownAt a.val i : ℤ)-keep i where
  keep := kept
  due i hi := by
    have law := BillTest.Store.copy_law table_law same_cell
    by_cases e : ∃ j < 59649, key i = (table.cell j).key
    · obtain ⟨j,hj,e⟩ := e
      obtain ⟨name,live⟩ := paid_row hi hj e
      obtain ⟨z,hz,o⟩ := own_row hi hj e
      obtain ⟨w,hw,low,_⟩ := BillTest.Store.walk_reads law (D_holds a) hj
      obtain rfl := Option.some.inj (hz.symm.trans hw)
      rw [live,Bool.cond_true,name,same_cell j hj,low,o a.val a.2,Nat.cast_add,add_sub_cancel_left]
    have no : ∀ j < 59649, (table.cell j).key ≠ key i := fun j hj x ↦ e ⟨j,hj,x.symm⟩
    rw [unpaid hi no,Bool.cond_false,own_none hi no a.2,sub_self]

/-! ## One table of kept sums -/

/-- The kept sums by codes: the shared number at the place of a label, and zero at any other code. -/
def sums (p : Code) : ℤ := match names.find p with
  | some i => (keep i : ℤ)
  | none => 0

theorem sums_label : ∀ i < 60000, (keep i : ℤ) = sums (widths (label i)) := fun i hi ↦ by
  rw [sums,show names.find (widths (label i)) = some i from label_found hi]

theorem sums_nonneg (p : Code) : 0 ≤ sums p := by
  rw [sums]
  split
  · exact Int.natCast_nonneg _
  exact le_rfl

/-- The number at the empty code is the one that the start test of the bills has read. -/
theorem sums_root : sums [] = 1125177934813463 := by
  have h := sums_label 0 (by norm_num)
  rw [show widths (label 0) = [] from rfl] at h
  rw [← h]
  exact congrArg Int.ofNat (by decide +kernel : keep 0 = 1125177934813463)

/-! ## The tests of one record -/

theorem record_start (a : Fin 80) : StartLaw (record a).chain (record a).kept.value := by
  have h := start_all lane_nth a.val a.2
  rwa [nth_val] at h

theorem record_floors (a : Fin 80) : ∀ i, 0 < i → i < 60000 → (record a).floorOk ratePos i = true := by
  have h := floors_all lane_nth a.val a.2
  rwa [nth_val] at h

/-- The walks of one record in natural numbers: the trunk, and the branch below each cut from the state there. -/
theorem record_parts (a : Fin 80) (mode : Bool) :
    (trunk cutAt 18 0).walkN ((record a).natTable ratePos upperPos keep (ownAt a.val) (capPos 0) 18) mode
      (fun c ↦ Lanes.site a.val (entry (read sites) mode c)) (none,[]) = true ∧
    ∀ c ∈ (trunk cutAt 18 0).cuts, (branch c).walkN ((record a).natTable ratePos upperPos keep (ownAt a.val) (capPos 0) 18)
      mode (fun c ↦ Lanes.site a.val (entry (read sites) mode c)) (Lanes.site a.val (entry (read sites) mode c)) = true := by
  have h := walks_all lane_nth mode a.val a.2
  rwa [nth_val] at h

theorem record_walks (a : Fin 80) {K : Code → ℤ} (kept : ∀ i < 60000, (keep i : ℤ) = K (widths (label i)))
    (mode : Bool) : tree.walk commonRates ((D a).floors commonRates) (D a).chain
      ((D a).charges widths picks (runsOf BillTest.Store.index BillTest.Store.rows K)) mode (none,[]) = true :=
  site_walk (record a) (record_start a) (record_floors a) (own := ownAt a.val) (fun _ ↦ add_sub_cancel _ _)
    (dues_all a kept) cutAt (record_parts a mode).1 (record_parts a mode).2

/-! ## The six premises -/

/-- **The tests of all eighty sites in both modes**, in the words of the premises `start`, `first`, `safe`, `rows`,
`falls` and `walks` of `finite80_of_parts`, for the common rates and the one family `D`. -/
theorem tests_all {K : Code → ℤ} (kept : ∀ i < 60000, (keep i : ℤ) = K (widths (label i))) :
    (∀ a, StartLaw (D a).chain (D a).empty) ∧ (∀ a, 0 ≤ (D a).empty 0) ∧
    (∀ a, ∀ f ∈ menu.labels, f ≠ .nil → ∀ mode : Bool, ∀ d ∈ range 5,
      0 ≤ ((D a).floors commonRates).slack mode f d) ∧
    (∀ a, ∀ f ∈ menu.labels, rowOk ((D a).floors commonRates) (D a).kept f = true) ∧
    (∀ a, ∀ f ∈ menu.labels, fallOk ((D a).floors commonRates) f = true) ∧
    ∀ a, ∀ mode : Bool, tree.walk commonRates ((D a).floors commonRates) (D a).chain
      ((D a).charges widths picks (runsOf BillTest.Store.index BillTest.Store.rows K)) mode (none,[]) = true :=
  have parts (a : Fin 80) := site_floors (record a) (record_start a) (record_floors a)
  ⟨record_start,fun _ ↦ Int.natCast_nonneg _,fun a ↦ (parts a).1,fun a ↦ (parts a).2.1,fun a ↦ (parts a).2.2,
    fun a ↦ record_walks a kept⟩

/-- **The same with nothing left to supply.** -/
theorem tests_sums : type_of% (tests_all sums_label) := tests_all sums_label

end
end Domino.Motif.Bind.Rule.Lanes.Data
