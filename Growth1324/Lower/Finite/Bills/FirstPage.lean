module

public import Growth1324.Lower.Data.Bills.FirstPage
public import Growth1324.Lower.Data.Sites.Discounts
public import Growth1324.Lower.Finite.Copies.Stored.FirstPage

/-! # The real page passes, at all eighty sites

First the sheet of the 64 copies, then the presence of every word, then the two tests. `page_bills` is the premise
`bills` of `finite80_of_parts` for this sheet. It requires matching ends, the stated root sum, nonnegative kept sums
on picks and, at each site, the specified chain parameters and agreement on bills and discounts. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.BillTest.Real
open Checker Checker.Direct Checker.Direct.Cuts Rule PackedSite SiteWords SiteWords.Real
open Assembly (sourceCodes home picksOf budgetOf sourceOf placeOf SiteData Holds fill fill_holds)
open Ticks.Real (ps frame law seed)

local notation "tens" => (10^16 : ℕ)
local notation "low16" => (11125177934813463 : ℕ)
local notation "high16" => (11267831542479283 : ℕ)

/-! ## The sheet -/

theorem copies_ok : Ticks.pageOk tens low16 high16 frame rowWord ((cell 63).key+1) 64 0 (cell 0).key = true := by
  decide +kernel

theorem copies : Ticks.RangeLaw tens low16 high16 frame cell 0 64 (cell 0).key ((cell 63).key+1) :=
  .of_page copies_ok

/-- The sheet of the 64 copies. -/
noncomputable def sheet : Copy.Sheet tens low16 high16 (sourceCodes ps) := Ticks.sheetOf law copies

/-! ## Every word is there -/

theorem bills_ok : bills.holds billWord 0 64 = true := by decide +kernel
theorem seed_ok : billWord seedWord = true := by decide +kernel

/-- The columns of all sites. -/
noncomputable def lanes : BillLanes := lanesOf bills.get fees.get seedWord

/-- **What a reader sees.** Each row word is stored. In each site lane the parts are below 2^52, bits from 156 on are
zero, and `Form.read` gives the number in the lane, for the lower and for the upper bill. -/
theorem bill_present {j : ℕ} (hj : j < 64) : ∃ z, bills.get j = some z ∧ ∀ a, BillLane z a ∧
    (lanes.site a).lo j = some ((digit z a.val % 2^104 : ℕ) : ℤ) ∧
    (lanes.site a).hi j = some (((digit z a.val % 2^104 : ℕ) : ℤ)+((digit z a.val / 2^104 : ℕ) : ℤ)) := by
  obtain ⟨z,hz,ok⟩ := Bank.holds_get bills_ok (Nat.zero_le j) hj
  refine ⟨z,hz,fun a ↦ ?_⟩
  have l := billWord_lane ok a
  refine ⟨l,?_,?_⟩
  · rw [lanes,site_lo,hz,Option.map_some,l.lower]
  · rw [lanes,site_hi,hz,Option.map_some,l.upper,l.lower]

/-! ## The two tests -/

theorem names_ok : namesOk index cell rows 64 0 = true := by decide +kernel

theorem first_paid : lanesOk lanes rows 32 0 = true := by decide +kernel
theorem second_paid : lanesOk lanes rows 32 32 = true := by decide +kernel

theorem named : Named index cell rows 0 64 := .of names_ok
theorem paid : Paid lanes rows 0 64 := (Paid.of first_paid).join (m := 32) (.of second_paid)

/-! ## The start of each site -/

theorem start_ok : ∀ a : Fin 80, startOk (lanes.site a) ⟨chainAt a.val,11125177934813463,fun _ ↦ 0⟩
    2891032494135920 1125177934813463 0 = true := by decide +kernel

theorem seed_budget : budgetOf sheet seed none = 2891032494135920 := by
  obtain ⟨_,_,c⟩ := Ticks.seed_row (seed := seed) law Ticks.Real.seed_ok sheet Ticks.Real.seed_source.symm
  exact c.trans (congrArg Nat.cast Ticks.Real.seed_budget)

/-! ## The premise -/

/-- **The premise `bills` of `finite80_of_parts`** for the 64 real labels. -/
theorem page_bills {D : Fin 80 → SiteData ps.length} (holds : ∀ a, Holds index (lanes.site a) (D a))
    (first : ∀ a, (D a).chain.a = chainAt a.val) (second : ∀ a, (D a).chain.b = 11125177934813463)
    {T : RunTable} (agrees : Agrees T cell rows 64) (root : T.keep [] = 1125177934813463)
    (nn : ∀ x ∈ picksOf sheet, 0 ≤ T.keep x.1) :
    ∀ a, BillLaw (picksOf sheet) none (budgetOf sheet seed)
      (fun t ↦ (D a).discount (home (sourceOf sheet seed t))) T (D a).chain (D a).bills :=
  Assembly.store_bills law copies seed (depth := 6) (by decide) named paid agrees nn holds fun a ↦ by
    rw [show Ticks.sheetOf law copies = sheet from rfl,seed_budget,root,
      startOk_congr (C := (D a).chain) (C' := ⟨chainAt a.val,11125177934813463,fun _ ↦ 0⟩) (first a) (second a)]
    exact start_ok a

/-- The run table that reads its ends from the page. -/
theorem page_agrees (keep : Code → ℤ) : Agrees (runsOf index rows keep) cell rows 64 :=
  Assembly.store_agrees law copies (depth := 6) (by decide) named keep

/-- The site data that read the words of the page. -/
noncomputable def siteOf (base : Fin 80 → SiteData ps.length) (z : Fin 80 → ℕ → ℤ) (a : Fin 80) : SiteData ps.length :=
  fill { base a with chain := ⟨chainAt a.val,11125177934813463,z a⟩ } index (lanes.site a)

/-- The premise with nothing left but the kept sums, which another table gives. -/
theorem page_bills_all (base : Fin 80 → SiteData ps.length) (z : Fin 80 → ℕ → ℤ) {keep : Code → ℤ}
    (root : keep [] = 1125177934813463) (nn : ∀ x ∈ picksOf sheet, 0 ≤ keep x.1) :
    ∀ a, BillLaw (picksOf sheet) none (budgetOf sheet seed)
      (fun t ↦ (siteOf base z a).discount (home (sourceOf sheet seed t))) (runsOf index rows keep)
      (siteOf base z a).chain (siteOf base z a).bills :=
  page_bills (fun a ↦ fill_holds _ index (lanes.site a)) (fun _ ↦ rfl) (fun _ ↦ rfl) (page_agrees keep) root nn

end Domino.Motif.Bind.BillTest.Real
