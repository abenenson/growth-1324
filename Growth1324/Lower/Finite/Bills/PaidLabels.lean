module

public import Growth1324.Lower.Finite.Bills.AllLabels
public import Growth1324.Lower.Finite.Bills.FirstPage

/-! # The bills of all paid labels, at all eighty sites

`bills_law` is the premise `bills` of `finite80_of_parts` for the sheet of all 59,649 copies. Four things come from
elsewhere: the law of the copies (`h`), a run table that agrees with the stored ends (`agrees`), its kept sums
(`root`, `nn`), and site data that read these words (`holds`, `first`, `second`). -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.BillTest.Store
open Checker Checker.Direct Rule PackedSite SiteWords SiteWords.Real
open Assembly (sourceCodes home picksOf budgetOf sourceOf placeOf SiteData Holds fill fill_holds)
open Ticks.Real (ps frame law seed)
open _root_.Domino.Motif.Bind.BillTest.Real (seedWord chainAt)

local notation "tens" => (10^16 : ℕ)
local notation "low16" => (11125177934813463 : ℕ)
local notation "high16" => (11267831542479283 : ℕ)

/-- What the store asks of the copies. -/
abbrev CopyLaw (u v : ℕ) : Prop := Ticks.RangeLaw tens low16 high16 frame cell 0 59649 u v

/-! ## Every word is there -/

theorem word_present {j : ℕ} (hj : j < 59649) : ∃ z, bills.find j = some z ∧ billWord z = true ∧ fits z = true := by
  obtain ⟨z,hz,ok⟩ := Bank.holds_get bills_ok (Nat.zero_le j) hj
  rw [Bool.and_eq_true] at ok
  exact ⟨z,(Bank.find_eq _ _).trans hz,ok⟩

/-- **What a reader sees.** Each row word is stored. In each site lane the parts are below 2^52, bits from 156 on are
zero, and `lower` and `upper` give the bills that the tests read. -/
theorem bill_present {j : ℕ} (hj : j < 59649) : ∃ z, bills.find j = some z ∧ ∀ a, BillLane z a ∧
    (lanes.site a).lo j = some ((lower a.val z : ℕ) : ℤ) ∧ (lanes.site a).hi j = some ((upper a.val z : ℕ) : ℤ) ∧
    0 < lower a.val z ∧ lower a.val z < 2^64 := by
  obtain ⟨z,hz,ok,fit⟩ := word_present hj
  refine ⟨z,hz,fun a ↦ ?_⟩
  have l := billWord_lane ok a
  refine ⟨l,?_,?_,?_,fits_lower fit a.isLt⟩
  · rw [lanes,site_lo,hz,Option.map_some,read_lower]
  · rw [lanes,site_hi,hz,Option.map_some,read_upper]
  · have p := l.stored
    rw [read_lower] at p
    exact_mod_cast p

/-- **Nothing is stored past the last label.** -/
theorem bill_absent {j : ℕ} (hj : 59649 ≤ j) : bills.find j = none :=
  (Bank.find_eq _ _).trans (Bank.holds_none bills_ok (.inr hj))

/-- What a file of bills proves is enough for its columns. -/
theorem holds_fits {t : Bank} {s e : ℕ} (h : t.holds (fun z ↦ billWord z && fits z) s e = true) :
    t.holds fits s e = true := by
  induction t generalizing s e with
  | leaf k w =>
    simp only [Bank.holds,Bool.and_eq_true] at h ⊢
    exact ⟨h.1,h.2.1,h.2.2.2⟩
  | fork p l r hl hr =>
    rw [Bank.holds,Bool.and_eq_true] at h ⊢
    exact ⟨hl h.1,hr h.2⟩

/-- **The column of a site.** Number `j` of the packed lower bills is the lower bill that the tests read. A walk may
bind the column of a file in the same way, from the test of that file. -/
theorem site_column (a : Fin 80) {j : ℕ} (hj : j < 59649) : ∃ z, bills.find j = some z ∧
    ((Nat.land (Nat.shiftRight (bills.column a.val 0) (64*j)) (2^64-1) : ℕ) : ℤ) = Form.read a (low z) := by
  obtain ⟨z,hz,q⟩ := column_read a (holds_fits bills_ok) (Nat.zero_le j) hj
  exact ⟨z,(Bank.find_eq _ _).trans hz,q⟩

/-! ## The start of each site -/

theorem start_ok : ∀ a : Fin 80, startOk (lanes.site a) ⟨chainAt a.val,11125177934813463,fun _ ↦ 0⟩
    2891032494135920 1125177934813463 0 = true := by decide +kernel

/-! ## The premise -/

variable {u v : ℕ} (h : CopyLaw u v)

theorem seed_budget : budgetOf (Ticks.sheetOf law h) seed none = 2891032494135920 := by
  obtain ⟨_,_,c⟩ := Ticks.seed_row (seed := seed) law Ticks.Real.seed_ok (Ticks.sheetOf law h)
    Ticks.Real.seed_source.symm
  exact c.trans (congrArg Nat.cast Ticks.Real.seed_budget)

/-- **The premise `bills` of `finite80_of_parts`** for all paid labels. -/
theorem bills_law {D : Fin 80 → SiteData ps.length} (holds : ∀ a, Holds index (lanes.site a) (D a))
    (first : ∀ a, (D a).chain.a = chainAt a.val) (second : ∀ a, (D a).chain.b = 11125177934813463)
    {T : RunTable} (agrees : Agrees T cell rows 59649) (root : T.keep [] = 1125177934813463)
    (nn : ∀ x ∈ picksOf (Ticks.sheetOf law h), 0 ≤ T.keep x.1) :
    ∀ a, BillLaw (picksOf (Ticks.sheetOf law h)) none (budgetOf (Ticks.sheetOf law h) seed)
      (fun t ↦ (D a).discount (home (sourceOf (Ticks.sheetOf law h) seed t))) T (D a).chain (D a).bills :=
  Assembly.store_bills law h seed (depth := 16) (by decide) named paid agrees nn holds fun a ↦ by
    rw [seed_budget h,root,
      startOk_congr (C := (D a).chain) (C' := ⟨chainAt a.val,11125177934813463,fun _ ↦ 0⟩) (first a) (second a)]
    exact start_ok a

include h in
/-- The run table that reads its ends from the store. -/
theorem store_agrees (keep : Code → ℤ) : Agrees (runsOf index rows keep) cell rows 59649 :=
  Assembly.store_agrees law h (depth := 16) (by decide) named keep

/-- The site data that read the words of the store. -/
noncomputable def siteOf (base : Fin 80 → SiteData ps.length) (z : Fin 80 → ℕ → ℤ) (a : Fin 80) : SiteData ps.length :=
  fill { base a with chain := ⟨chainAt a.val,11125177934813463,z a⟩ } index (lanes.site a)

/-- The premise with nothing left but the law of the copies and the kept sums. -/
theorem bills_all (base : Fin 80 → SiteData ps.length) (z : Fin 80 → ℕ → ℤ) {keep : Code → ℤ}
    (root : keep [] = 1125177934813463) (nn : ∀ x ∈ picksOf (Ticks.sheetOf law h), 0 ≤ keep x.1) :
    ∀ a, BillLaw (picksOf (Ticks.sheetOf law h)) none (budgetOf (Ticks.sheetOf law h) seed)
      (fun t ↦ (siteOf base z a).discount (home (sourceOf (Ticks.sheetOf law h) seed t))) (runsOf index rows keep)
      (siteOf base z a).chain (siteOf base z a).bills :=
  bills_law h (fun a ↦ fill_holds _ index (lanes.site a)) (fun _ ↦ rfl) (fun _ ↦ rfl) (store_agrees h keep) root nn

include h in
/-- **What a walk reads.** For site data that read these words, the bills of the label of row `j` are the cheap reads
of its word. -/
theorem walk_reads {D : SiteData ps.length} {a : Fin 80} (holds : Holds index (lanes.site a) D) {j : ℕ}
    (hj : j < 59649) : ∃ z, bills.find j = some z ∧ D.bills.lo (cell j).label = ((lower a.val z : ℕ) : ℤ) ∧
      D.bills.hi (cell j).label = ((upper a.val z : ℕ) : ℤ) := by
  obtain ⟨z,hz,_⟩ := word_present hj
  exact ⟨z,hz,Assembly.store_lower law h (depth := 16) (by decide) holds hj hz⟩

end Domino.Motif.Bind.BillTest.Store
