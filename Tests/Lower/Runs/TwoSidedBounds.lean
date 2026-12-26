import Growth1324.Lower.Finite.Runs.IntervalTable

/-! # Controls for the two-sided run bounds

A seven-row table at the exact grid of the lower target, used on a real assignment with five
paid profiles. The table is small and made up for this test. It is no part of a witness.

Accepted controls include a zero bill, negative bills, a listed but unpaid prefix and the first
and last cuts. Some tests change one endpoint. `flat_root` changes the root and all seven rows.
`no_smaller` and `whole_differs` also disprove specific proposed upper bounds. -/

set_option autoImplicit false

namespace Clients.RunTests
open Domino Domino.Forest Domino.Motif Domino.Motif.Bind
open Domino.Checker.Direct Domino.Checker.Direct.Cuts Domino.Checker.Direct.Cuts.Jump
noncomputable section

/-! ## The table and the root -/

/-- The same number as `Domino.Motif.Join.grid`. -/
def grid : ℕ := 11000001*10^18

def params : Params := ⟨grid,⟨1112517793481346381433349,1112517793481346381433350⟩⟩

def shelf : Shelf :=
  .fork 67
    (.fork 2 (.tip [] ⟨10000000000000000,10000000000000000⟩)
      (.fork 35 (.tip [1] ⟨11267831542479284,11267831542479285⟩)
        (.tip [0,2] ⟨12696402766969109,12696402766969110⟩)))
    (.fork 2084
      (.fork 1124 (.tip [1,2] ⟨12877521532877755,12877521532877756⟩)
        (.tip [0,2,3] ⟨14714255906055651,14714255906055653⟩))
      (.fork 2148 (.tip [1,0,3] ⟨14510174331711615,14510174331711617⟩)
        (.tip [1,2,3] ⟨14947122883402737,14947122883402738⟩)))

theorem root_ok : rootOK params 48 = true := by decide +kernel
theorem shelf_ok : shelf.ok params = true := by decide +kernel

def r8 : ℝ := small grid

theorem small_root : SmallRoot params.g r8 :=
  small_ok (show 4*unit < grid by decide +kernel)

theorem rows : ∀ q e, shelf.read q = some e → rowOK params shelf.read q e = true :=
  fun _ _ x ↦ Shelf.found shelf_ok x

/-! ## A real assignment -/

def leaf : Forest := .node .nil .nil
def pair : Forest := .node .nil leaf
def nest : Forest := .node leaf .nil
def three : Forest := .node .nil pair
def both : Forest := .node leaf leaf
def tail : Forest := .node .nil nest

def menu : Menu where
  labels := {.nil,leaf,pair,nest,three,both,tail}
  empty := by decide +kernel
  singleton := by decide +kernel
  closed := by decide +kernel
  internal := by decide +kernel

def prices : Prices Unit where
  code _ := []
  budget _ := 1
  score _ _ := 0
  complete _ := whole_nil
  nn _ := zero_le_one

/-- `nest` is a label but is not paid, so no prior cut may read it. -/
def roster : Roster menu prices where
  seed := ()
  empty := rfl
  pos := zero_lt_one
  entries := [(leaf,()),(pair,()),(three,()),(both,()),(tail,())]
  valid := by
    have h : ∀ a ∈ [(leaf,()),(pair,()),(three,()),(both,()),(tail,())],
        a.1 ∈ menu.labels ∧ a.1 ≠ Forest.nil := by decide +kernel
    exact fun a ha ↦ ⟨(h a ha).1,(h a ha).2,.inl rfl,fun _ ↦ zero_lt_one⟩
  agree _ _ _ _ _ := rfl

def paid : Assignment menu prices := roster.assignment

def widths (f : Forest) (i : ℕ) : ℕ :=
  match (Context.gaps f ++ [f])[i]? with
  | none => 0
  | some a => nodes a

theorem code_eq {f : Forest} {p : Code} (len : p.length = nodes f)
    (w : ∀ i ≤ nodes f, width p i = widths f i) : Context.code f = p := by
  refine Context.ext_width ((Context.code_length f).trans len.symm) fun i hi ↦ ?_
  rw [Context.code_length] at hi
  have lt : i < (Context.gaps f ++ [f]).length := by
    rw [List.length_append,Context.gap_length,List.length_singleton]
    omega
  have e := List.getElem?_eq_getElem lt
  rw [Context.gap_width e,w i hi,widths,e]

def paidCodes : List (Code × Unit) := [([1],()),([1,2],()),([1,2,3],()),([0,2,3],()),([1,0,3],())]

theorem codes : roster.entries.map (fun a ↦ (Context.code a.1,a.2)) = paidCodes := by
  have a : Context.code leaf = [1] := code_eq (by decide +kernel) (by decide +kernel)
  have b : Context.code pair = [1,2] := code_eq (by decide +kernel) (by decide +kernel)
  have c : Context.code three = [1,2,3] := code_eq (by decide +kernel) (by decide +kernel)
  have d : Context.code both = [0,2,3] := code_eq (by decide +kernel) (by decide +kernel)
  have e : Context.code tail = [1,0,3] := code_eq (by decide +kernel) (by decide +kernel)
  simp only [roster,List.map_cons,List.map_nil,a,b,c,d,e]
  rfl

theorem pick (p : Code) : paid.pick p = pickOf paidCodes p := roster_pick roster codes p

/-! ## Accepted: every prior cut -/

theorem cover : CoverLaw shelf.read paidCodes := by decide +kernel

/-- The upper half at every prior cut of every paid profile, read straight from the store. -/
theorem upper : ∀ p i, paid.pick p = some i → ∀ k ∈ paid.prior p,
    run (Cuts.rate grid) (den grid r8) (Jump.suffix p (max 1 k)) ≤
      tick ((runTable shelf.read fun _ ↦ 0).right p k) :=
  upper_paths (h := params) (T := runTable shelf.read fun _ ↦ 0) small_root
    (root_valid root_ok small_root) rows pick (cover.paths _)

theorem keep_zero (p : Code) : tick 0 ≤ coefficient grid r8 p := by
  rw [tick_zero]
  exact div_nonneg (tsum_nonneg fun _ ↦ by unfold Cuts.rate; positivity)
    (Wider.den_nn (g := grid) small_root)

/-- The record that the site tables consume, with no remaining premise. -/
theorem facts : RunFacts paid grid r8 (runTable shelf.read fun _ ↦ 0) :=
  run_facts small_root root_ok shelf_ok pick (cover.paths _) keep_zero

/-- A table written out cut by cut also passes. -/
def cuts : List ((Code × ℕ) × ℤ × ℤ) :=
  [(([1],0),10000000000000000,10000000000000000),
    (([1,2],0),11267831542479284,11267831542479285),
    (([1,2],1),11267831542479284,11267831542479285),
    (([1,2,3],0),12877521532877755,12877521532877756),
    (([1,2,3],1),12877521532877755,12877521532877756),
    (([1,2,3],2),11267831542479284,11267831542479285),
    (([0,2,3],0),12877521532877755,12877521532877756),
    (([1,0,3],0),12696402766969109,12696402766969110),
    (([1,0,3],1),12696402766969109,12696402766969110)]

def written : RunTable where
  left p k := ((cuts.lookup (p,k)).getD (0,0)).1
  right p k := ((cuts.lookup (p,k)).getD (0,0)).2
  keep _ := 0

theorem written_ok : PathLaw shelf.read paidCodes written := by decide +kernel

theorem written_facts : RunFacts paid grid r8 written :=
  run_facts small_root root_ok shelf_ok pick written_ok keep_zero

/-- All three cuts of the longest chain, the last one included. -/
theorem all_cuts : paid.prior [1,2,3] = {0,1,2} :=
  (prior_eq pick _).trans (by decide +kernel)

/-- The unpaid label [0,2] is skipped, and cut zero stays. -/
theorem skipped : paid.prior [0,2,3] = {0} := (prior_eq pick _).trans (by decide +kernel)

/-- Cut zero of a single vertex leaves nothing, whose run is one. -/
theorem first_cut : paid.prior [1] = {0} ∧ Jump.suffix [1] (max 1 0) = [] :=
  ⟨(prior_eq pick _).trans (by decide +kernel),by decide +kernel⟩

/-! ## Accepted: the zero bill and negative bills -/

def bills : List (Code × ℤ × ℤ) :=
  [([],10000000000000000,10000000000000000),([1],0,0),
    ([1,2],-1267831542479285,-1267831542479284),
    ([1,2,3],-1448950308387932,-1448950308387929),
    ([0,2,3],-2877521532877756,-2877521532877755),
    ([1,0,3],-2696402766969110,-2696402766969109)]

def lo (p : Code) : ℤ := ((bills.lookup p).getD (0,0)).1
def hi (p : Code) : ℤ := ((bills.lookup p).getD (0,0)).2

theorem bill_checks : ∀ a ∈ paidCodes,
    lo a.1*unit16 ≤ unit16*unit16-∑ k ∈ priorN paidCodes a.1,
      upperZ (hi (a.1.take k)) (written.left a.1 k) (written.right a.1 k) ∧
    unit16*unit16-∑ k ∈ priorN paidCodes a.1,
      lowerZ (lo (a.1.take k)) (written.left a.1 k) (written.right a.1 k) ≤ hi a.1*unit16 := by
  decide +kernel

private theorem sign_tick (a : ℤ) : 0 ≤ tick a ↔ 0 ≤ a := by
  refine ⟨fun h ↦ ?_,tick_nn⟩
  by_contra n
  exact absurd h (not_le.mpr ((tick_lt (not_le.mp n)).trans_eq tick_zero))

private theorem high_real (a l h : ℤ) :
    highProduct (tick a) (tick l) (tick h) = ((upperZ a l h : ℤ):ℝ)/(10^16*10^16) := by
  simp only [highProduct,upperZ,sign_tick]
  split <;> (unfold tick; push_cast; ring)

private theorem low_real (a l h : ℤ) :
    lowProduct (tick a) (tick l) (tick h) = ((lowerZ a l h : ℤ):ℝ)/(10^16*10^16) := by
  simp only [lowProduct,lowerZ,sign_tick]
  split <;> (unfold tick; push_cast; ring)

/-- `BillBounds` for budget one and discount one. Its path field is the theorem under test. -/
def signed : BillBounds paid (fun _ ↦ (1:ℝ)) grid r8 where
  lo p := tick (lo p)
  hi p := tick (hi p)
  left p k := tick (written.left p k)
  right p k := tick (written.right p k)
  seed := by
    have a : lo [] = unit16 := by decide +kernel
    have b : hi [] = unit16 := by decide +kernel
    rw [a,b,tick_one]
    change (1:ℝ) ≤ 1*1 ∧ (1:ℝ)*1 ≤ 1
    norm_num
  paths := written_facts.paths
  lower p i hp := by
    have q := (bill_checks (p,i) (pickOf_mem ((pick p).symm.trans hp))).1
    rw [prior_eq pick]
    simp only [high_real]
    rw [← Finset.sum_div,← Int.cast_sum]
    generalize (∑ k ∈ priorN paidCodes p, _ : ℤ) = s at q ⊢
    have e : (lo p:ℝ)*10^16 ≤ 10^16*10^16-s := by
      change lo p*10^16 ≤ 10^16*10^16-s at q
      exact_mod_cast q
    change tick (lo p) ≤ 1*1-_
    unfold tick
    linarith only [e]
  upper p i hp := by
    have q := (bill_checks (p,i) (pickOf_mem ((pick p).symm.trans hp))).2
    rw [prior_eq pick]
    simp only [low_real]
    rw [← Finset.sum_div,← Int.cast_sum]
    generalize (∑ k ∈ priorN paidCodes p, _ : ℤ) = s at q ⊢
    have e : (10:ℝ)^16*10^16-s ≤ hi p*10^16 := by
      change 10^16*10^16-s ≤ hi p*10^16 at q
      exact_mod_cast q
    change 1*1-_ ≤ tick (hi p)
    unfold tick
    linarith only [e]

theorem bill (p : Code) (h : paid.pick p ≠ none) :
    tick (lo p) ≤ paid.weight (fun _ ↦ (1:ℝ)) (Cuts.rate grid) (den grid r8) p ∧
      paid.weight (fun _ ↦ (1:ℝ)) (Cuts.rate grid) (den grid r8) p ≤ tick (hi p) :=
  signed.sound small_root p (.inr h)

/-- The bill of a single vertex is exactly zero. -/
theorem zero_bill : paid.weight (fun _ ↦ (1:ℝ)) (Cuts.rate grid) (den grid r8) [1] = 0 := by
  have b := bill [1] (by rw [pick]; decide +kernel)
  rw [show lo [1] = 0 by decide +kernel,show hi [1] = 0 by decide +kernel,tick_zero] at b
  exact le_antisymm b.2 b.1

/-- A negative bill feeds a later bill, which reads the upper end for its own upper bound. -/
theorem negative_bills :
    paid.weight (fun _ ↦ (1:ℝ)) (Cuts.rate grid) (den grid r8) [1,2] < 0 ∧
      paid.weight (fun _ ↦ (1:ℝ)) (Cuts.rate grid) (den grid r8) [1,2,3] < 0 := by
  have a := (bill [1,2] (by rw [pick]; decide +kernel)).2
  have b := (bill [1,2,3] (by rw [pick]; decide +kernel)).2
  constructor
  · exact a.trans_lt ((tick_lt (by decide +kernel)).trans_eq tick_zero)
  exact b.trans_lt ((tick_lt (by decide +kernel)).trans_eq tick_zero)

/-- For a negative bill the upper end is the wrong factor in an upper product. -/
theorem wrong_end : ¬ ∀ a l h V : ℝ, l ≤ V → V ≤ h → 0 ≤ V → a*V ≤ a*h := by
  intro bad
  have := bad (-1) 0 2 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

/-! ## Accepted at the edge -/

def change (f : Code → Box → Box) : Shelf → Shelf
  | .tip p e => .tip p (f p e)
  | .fork j a b => .fork j (change f a) (change f b)

def put (q : Code) (e : Box) : Shelf → Shelf := change fun p x ↦ if p == q then e else x

/-- Every lower end may be zero, so the upper half can be used alone. -/
theorem upper_only : (change (fun _ e ↦ ⟨0,e.hi⟩) shelf).ok params = true := by decide +kernel

/-- A final row may be loose above. Rows that read it would have to be loose as well. -/
theorem loose_leaf : (put [1,2,3] ⟨0,20000000000000000⟩ shelf).ok params = true := by
  decide +kernel

/-! ## Refused, one change at a time -/
/-- An upper end that is one unit too low at `[1]`, and one that is two units too low at `[0,2,3]`. -/
theorem low_by_one :
    (put [1] ⟨11267831542479284,11267831542479284⟩ shelf).ok params = false ∧
    (put [0,2,3] ⟨14714255906055651,14714255906055651⟩ shelf).ok params = false := by
  decide +kernel

theorem high_by_one :
    (put [1] ⟨11267831542479285,11267831542479285⟩ shelf).ok params = false := by decide +kernel

theorem zero_upper : (put [1] ⟨0,0⟩ shelf).ok params = false := by decide +kernel

theorem empty_below_one :
    (put [] ⟨9999999999999999,9999999999999999⟩ shelf).ok params = false := by decide +kernel

/-- Remove one interval that another row reads. -/
def without (q : Code) : Shelf → Shelf
  | .tip p e => .tip (if p == q then [40] else p) e
  | .fork j a b => .fork j (without q a) (without q b)

theorem missing_row : (without [0,2] shelf).ok params = false := by decide +kernel

theorem missing_cut : ¬ CoverLaw (without [0,2] shelf).read paidCodes := by decide +kernel

/-- With both root endpoints at one unit, the seven rows pass with both endpoints equal to one.
The root test is what refuses this. -/
theorem flat_root :
    (change (fun _ _ ↦ ⟨10000000000000000,10000000000000000⟩) shelf).ok
      ⟨grid,⟨unit,unit⟩⟩ = true ∧ rootOK ⟨grid,⟨unit,unit⟩⟩ 48 = false := by decide +kernel

theorem root_by_one :
    rootOK ⟨grid,⟨1112517793481346381433349,1112517793481346381433349⟩⟩ 48 = false ∧
    rootOK ⟨grid,⟨1112517793481346381433350,1112517793481346381433350⟩⟩ 48 = false := by
  decide +kernel

/-- The root test rejects the box from one to nine units. -/
theorem large_root : rootOK ⟨grid,⟨unit,9*unit⟩⟩ 48 = false := by decide +kernel

def one (l h : ℤ) : RunTable := ⟨fun _ _ ↦ l,fun _ _ ↦ h,fun _ ↦ 0⟩

/-- Signs, zero and the last digit at the cut [1,2], 1. The first entry is the accepted twin. -/
theorem cut_controls :
    cutOK shelf.read (one 11267831542479284 11267831542479285) [1,2] 1 = true ∧
    cutOK shelf.read (one (-1) 11267831542479285) [1,2] 1 = true ∧
    cutOK shelf.read (one 0 11267831542479285) [1,2] 1 = true ∧
    cutOK shelf.read (one 11267831542479284 11267831542479284) [1,2] 1 = false ∧
    cutOK shelf.read (one 11267831542479285 11267831542479285) [1,2] 1 = false ∧
    cutOK shelf.read (one 0 0) [1,2] 1 = false ∧
    cutOK shelf.read (one 0 (-11267831542479285)) [1,2] 1 = false ∧
    cutOK shelf.read (one 11267831542479285 11267831542479284) [1,2] 1 = false := by
  decide +kernel

/-- Cut zero starts at position one. Reading from position zero, or one position late, fails. -/
theorem start_controls :
    cutOK shelf.read (one 12877521532877755 12877521532877756) [1,2] 0 = false ∧
    cutOK shelf.read (one 10000000000000000 10000000000000000) [1,2] 0 = false ∧
    cutOK shelf.read (one 10000000000000000 10000000000000000) [1,2] 1 = false := by
  decide +kernel

/-! ## The refused numbers are false, not only refused -/

theorem box_one : (⟨11267831542479284,11267831542479285⟩ : Box).Holds
    (grain*run (Cuts.rate grid) (den grid r8) [1]) :=
  Shelf.sound (h := params) (T := shelf) small_root (root_valid root_ok small_root) shelf_ok
    (show Normal [1] from rfl) rfl

theorem box_two : (⟨12877521532877755,12877521532877756⟩ : Box).Holds
    (grain*run (Cuts.rate grid) (den grid r8) [1,2]) :=
  Shelf.sound (h := params) (T := shelf) small_root (root_valid root_ok small_root) shelf_ok
    (show Normal [1,2] from rfl) rfl

/-- At the empty interval the upper entry is attained, so the strict inequality is false. -/
theorem not_strict :
    ¬ run (Cuts.rate grid) (den grid r8) (Jump.suffix [1] (max 1 0)) < tick (written.right [1] 0) := by
  have e : Jump.suffix [1] (max 1 0) = [] := by decide +kernel
  have t : written.right [1] 0 = unit16 := by decide +kernel
  rw [e,run_nil,t,tick_one]
  exact lt_irrefl _

/-! ## Accepted twins of the refused uses in `Tests/Lower/Rejects/Runs.lean` -/

theorem twin_ends : ∀ p i, paid.pick p = some i → ∀ k ∈ paid.prior p,
    run (Cuts.rate grid) (den grid r8) (Jump.suffix p (max 1 k)) ≤ tick (written.right p k) := by
  with_reducible exact fun p i hp k hk ↦ (written_facts.paths p i hp k hk).2

theorem rows_twin {r : ℝ} (hr : SmallRoot grid r) (valid : params.Valid r) {e : Box}
    (he : shelf.read [1] = some e) :
    e.Holds (grain*run (Cuts.rate params.g) (den params.g r) [1]) :=
  enclosed (h := params) hr valid rows (show Normal [1] from rfl) he

theorem twin_first (hp : paid.pick [1] = some ()) (hk : 0 ∈ paid.prior [1]) :
    run (Cuts.rate grid) (den grid r8) (Jump.suffix [1] (max 1 0)) ≤ tick (written.right [1] 0) := by
  with_reducible exact (written_facts.paths [1] () hp 0 hk).2

theorem twin_start (hp : paid.pick [1,2] = some ()) (hk : 0 ∈ paid.prior [1,2]) :
    run (Cuts.rate grid) (den grid r8) (Jump.suffix [1,2] (max 1 0)) ≤
      tick (written.right [1,2] 0) := by
  with_reducible exact (written_facts.paths [1,2] () hp 0 hk).2

/-- No upper entry below the stored lower end can be right: zero and negative ones included. -/
theorem no_smaller {n : ℤ} (h : n < 11267831542479284) :
    ¬ run (Cuts.rate grid) (den grid r8) (Jump.suffix [1,2] (max 1 1)) ≤ tick n := by
  have b := (grain_tick _).1.mp box_one.1
  have e : Jump.suffix [1,2] (max 1 1) = [1] := by decide +kernel
  rw [e]
  exact not_le.mpr ((tick_lt h).trans_le b)

/-- The entry for cut zero does not bound the run of the whole profile. -/
theorem whole_differs :
    ¬ run (Cuts.rate grid) (den grid r8) (Jump.suffix [1,2] 0) ≤ tick (written.right [1,2] 0) := by
  have b := (grain_tick _).1.mp box_two.1
  have e : Jump.suffix [1,2] 0 = [1,2] := by decide +kernel
  rw [e]
  exact not_le.mpr ((tick_lt (by decide +kernel)).trans_le b)

end
end Clients.RunTests
