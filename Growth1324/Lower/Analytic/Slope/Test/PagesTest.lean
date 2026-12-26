module

public import Growth1324.Lower.Analytic.Slope.PositiveSlope
public import Growth1324.Lower.Analytic.Slope.Turn.AnchorInterval

/-! # The slope test from separately built pages

`LineHalf.accepted` is one Boolean about `lineOf`, and `lineOf` sums over every listed row. Here the same
cell is computed from pages of rows. A page is evaluated on its own and leaves fourteen literal cells.

* Section 1: sums of cells over pages and over lists. Adding cells is exact on both ends, so these are
  equalities and no width is lost.
* Section 2: the fourteen sums over the rows. `lineTotal_eq` shows that `lineTotal` has no other one.
* Section 3: the record of one page, from a list of its rows and from any rows that agree with the site.
* Section 4: pages of rows from pages of labels.
* Section 5: the accepted test implies `readyTicks`, so the slope half needs no second test over all rows.
* Section 6: `LineHalf.ofPages`.

The twelve cells of the rows at anchor zero are kept apart until all pages are added. The products with the
line factors can round, so contracting them page by page can give a different cell.

The division into pages, the page records, the jets, the head and the accepted test are premises. None is
supplied here, so this file contains no unconditional bound. -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory.SlopePage
open Forest Station Spatial Arith
noncomputable section

/-! ## 1. Exact sums of cells -/

section Sums
variable {q : ℕ} {α ι : Type}

theorem cell_eq {a b : Compact.Cell q} (l : a.lo = b.lo) (h : a.hi = b.hi) (o : a.ok = b.ok) :
    a = b := by
  cases a
  cases b
  cases l
  cases h
  cases o
  rfl

theorem collect_same {I : Finset α} {v w : α → Compact.Cell q} (h : ∀ i ∈ I, v i = w i) :
    collect I v = collect I w :=
  cell_eq (Finset.sum_congr rfl fun i hi ↦ congrArg Compact.Cell.lo (h i hi))
    (Finset.sum_congr rfl fun i hi ↦ congrArg Compact.Cell.hi (h i hi))
    (decide_eq_decide.mpr (forall₂_congr fun i hi ↦ by rw [h i hi]))

/-- `Pages` is what an exact sum needs: every row is in a page, and in one page only. -/
theorem collect_pages [DecidableEq α] {rows : Finset α} {I : Finset ι} {R : ι → Finset α}
    (c : Pages rows I R) (v : α → Compact.Cell q) :
    collect rows v = collect I fun k ↦ collect (R k) v := by
  rw [c.cover]
  refine cell_eq (Finset.sum_biUnion c.apart) (Finset.sum_biUnion c.apart)
    (decide_eq_decide.mpr ⟨fun h k hk ↦ decide_eq_true fun j hj ↦ ?_,fun h j hj ↦ ?_⟩)
  · exact h j (Finset.mem_biUnion.mpr ⟨k,hk,hj⟩)
  obtain ⟨k,hk,hj⟩ := Finset.mem_biUnion.mp hj
  exact of_decide_eq_true (h k hk) j hj

theorem collect_product {β : Type} (I : Finset α) (J : Finset β) (v : α → β → Compact.Cell q) :
    collect I (fun i ↦ collect J (v i)) = collect (I ×ˢ J) fun j ↦ v j.1 j.2 := by
  refine cell_eq (Finset.sum_product I J fun j ↦ (v j.1 j.2).lo).symm
    (Finset.sum_product I J fun j ↦ (v j.1 j.2).hi).symm
    (decide_eq_decide.mpr ⟨fun h j hj ↦ ?_,fun h i hi ↦ decide_eq_true fun j hj ↦ ?_⟩)
  · obtain ⟨a,b⟩ := Finset.mem_product.mp hj
    exact of_decide_eq_true (h j.1 a) j.2 b
  exact h (i,j) (Finset.mem_product.mpr ⟨hi,hj⟩)

/-- The sum over a list, by recursion on the list. This is what the kernel evaluates. -/
def listCell (v : α → Compact.Cell q) : List α → Compact.Cell q
  | [] => Compact.Cell.zero
  | j :: L => v j+listCell v L

/-- A list without repetitions gives the sum over the finite set of its members. -/
theorem listCell_eq [DecidableEq α] (v : α → Compact.Cell q) {L : List α} (h : L.Nodup) :
    collect L.toFinset v = listCell v L := by
  induction L with
  | nil => exact cell_eq rfl rfl (decide_eq_true fun i hi ↦ absurd hi (Finset.notMem_empty i))
  | cons j L ih =>
    obtain ⟨n,h⟩ := List.nodup_cons.mp h
    have k : j ∉ L.toFinset := fun k ↦ n (List.mem_toFinset.mp k)
    rw [listCell,← ih h,List.toFinset_cons]
    refine cell_eq (Finset.sum_insert k) (Finset.sum_insert k) ?_
    change decide (∀ i ∈ insert j L.toFinset, (v i).ok = true) =
      ((v j).ok && decide (∀ i ∈ L.toFinset, (v i).ok = true))
    rw [Bool.eq_iff_iff,Bool.and_eq_true_iff,decide_eq_true_iff,decide_eq_true_iff]
    exact Finset.forall_mem_insert ..

theorem add_ok (a b : Compact.Cell q) : (a+b).ok = (a.ok && b.ok) := rfl
theorem mul_ok (a b : Compact.Cell q) : (a*b).ok = (a.ok && b.ok) := rfl

end Sums

/-! ## 2. The fourteen sums over the rows -/

/-- The sums that `lineTotal` takes over the listed rows: twelve for the rows at anchor zero, one for the
stopped rows, and the toll mass inside the anchor cell. -/
inductive Slot
  | val (i : Fin 6)
  | slope (i : Fin 6)
  | stopped
  | mass
  deriving DecidableEq

/-- One cell for each sum. -/
abbrev Cells := Slot → Compact.Cell (12+8)

/-- Fourteen cells written out. -/
def literal (val slope : Fin 6 → Compact.Cell (12+8)) (stopped mass : Compact.Cell (12+8)) : Cells
  | .val i => val i
  | .slope i => slope i
  | .stopped => stopped
  | .mass => mass

/-- Rows by depth and label. They may come from the recursion, from a store or from literals. -/
abbrev Rows := ℕ → Forest → Vec (SJet (12+8))

/-- What one listed row adds to each sum. The toll mass takes the absolute value of the toll. -/
def rowCell (t : Ticks) (row stop : Rows) (j : ℕ × Forest) : Cells
  | .val i => (fromTicks t j.1 j.2).toll*(termsOf (row j.1 j.2)).val i
  | .slope i => (fromTicks t j.1 j.2).toll*(termsOf (row j.1 j.2)).slope i
  | .stopped => (fromTicks t j.1 j.2).adjust*
      contract6 SeenJoin.seenFactors (termsOf (stop j.1 j.2))
  | .mass => absCell (fromTicks t j.1 j.2).toll

/-- The fourteen sums over the whole menu. -/
def menuCells (m : Menu) (t : Ticks) (row stop : Rows) : Cells := fun s ↦
  collect (seenRows m) fun j ↦ rowCell t row stop j s

/-- The tested cell from the sums, the anchor cell `B`, the fixed line `g` and the head `k`. No menu, no
label and no rate is an argument. -/
def tested (B : Compact.Cell (12+8)) (c : Cells) (g k : Terms 8) : Compact.Cell (12+8) :=
  SeenJoin.lineCell B ⟨fun i ↦ c (.val i),fun i ↦ c (.slope i)⟩ g+c .stopped+
    contract6 SeenJoin.seenFactors k

/-- `lineTotal` reads the rows only through the sums. The slot `mass` is not read here: it enters through
the choice of `B`, see `mass_eq`. -/
theorem lineTotal_eq (m : Menu) (t : Ticks) (B : Compact.Cell (12+8)) (row stop : Rows)
    (g k : Terms 8) :
    SeenJoin.lineTotal m t B
        (sumTerms (seenRows m) (fun j ↦ (fromTicks t j.1 j.2).toll) fun j ↦ row j.1 j.2) g
        (fun d u ↦ termsOf (stop d u)) k =
      tested B (menuCells m t row stop) g k := by
  have s : SeenJoin.stoppedCell m t SeenJoin.seenFactors (fun d u ↦ termsOf (stop d u)) =
      menuCells m t row stop .stopped :=
    collect_product (Finset.range 5) (m.labels.erase .nil) fun d u ↦
      (fromTicks t d u).adjust*contract6 SeenJoin.seenFactors (termsOf (stop d u))
  unfold SeenJoin.lineTotal
  rw [s]
  rfl

/-- The fixed line reads no table that is indexed by labels. -/
theorem gamma_labels (z : Arith.Site (SJet (12+8))) (a : Option ℕ → Bool → Forest → SJet (12+8))
    (l : Bool → Forest → Local (SJet (12+8))) (g : ℕ → Local (SJet (12+8)))
    (w : Option ℕ → Bool → Forest → Local (SJet (12+8))) :
    gammaOf {z with anchor := a, lastTest := l, gateTest := g, wholeTest := w} = gammaOf z := rfl

/-! ## 3. One page -/

/-- The record of one page `R`: fourteen literals, each equal to its sum over the rows of the page. -/
structure PageFacts (t : Ticks) (row stop : Rows) (R : Finset (ℕ × Forest)) (c : Cells) : Prop where
  cell : ∀ s, collect R (fun j ↦ rowCell t row stop j s) = c s

variable {t : Ticks} {row stop : Rows} {R : Finset (ℕ × Forest)} {c : Cells}

/-- The record from a list of the rows of the page. Each slot is a separate evaluation, so it can be a
separate theorem. -/
theorem pageOfList {L : List (ℕ × Forest)} (distinct : L.Nodup) (rows : L.toFinset = R)
    (cell : ∀ s, listCell (fun j ↦ rowCell t row stop j s) L = c s) : PageFacts t row stop R c := by
  subst rows
  exact ⟨fun s ↦ (listCell_eq _ distinct).trans (cell s)⟩

def slots : List Slot :=
  [.val 0,.val 1,.val 2,.val 3,.val 4,.val 5,.slope 0,.slope 1,.slope 2,.slope 3,.slope 4,.slope 5,
    .stopped,.mass]

theorem every_slot (s : Slot) : s ∈ slots := by
  cases s with
  | val i => fin_cases i <;> decide
  | slope i => fin_cases i <;> decide
  | stopped => decide
  | mass => decide

/-- All fourteen comparisons of one page as one Boolean. -/
def pageTest (t : Ticks) (row stop : Rows) (L : List (ℕ × Forest)) (c : Cells) : Bool :=
  slots.all fun s ↦ decide (listCell (fun j ↦ rowCell t row stop j s) L = c s)

theorem pageOfTest {L : List (ℕ × Forest)} (distinct : L.Nodup) (rows : L.toFinset = R)
    (ok : pageTest t row stop L c = true) : PageFacts t row stop R c :=
  pageOfList distinct rows fun s ↦ of_decide_eq_true (List.all_eq_true.mp ok s (every_slot s))

/-- The two families of rows that `lineOf` evaluates at a site. -/
def siteRow (z : Arith.Site (SJet (12+8))) : Rows := fun d u ↦ rowAt z 0 d u
def siteStop (z : Arith.Site (SJet (12+8))) : Rows := fun d u ↦ (states z u (some d)).K

/-- Other rows are the rows of the site, at five depths and the labels in `N`. -/
abbrev RowsAgree (z : Arith.Site (SJet (12+8))) (N : Finset Forest) (row stop : Rows) : Prop :=
  ∀ d < 5, ∀ u ∈ N, row d u = rowAt z 0 d u ∧ stop d u = (states z u (some d)).K

/-- A page that was evaluated on other rows is a page of the site. Only the labels of this page need to
agree, so every page can have its own rows. -/
theorem PageFacts.toSite (h : PageFacts t row stop R c) {z : Arith.Site (SJet (12+8))}
    {N : Finset Forest} (agree : RowsAgree z N row stop) (sub : R ⊆ Finset.range 5 ×ˢ N) :
    PageFacts t (siteRow z) (siteStop z) R c := by
  refine ⟨fun s ↦ Eq.trans (collect_same fun j hj ↦ ?_) (h.cell s)⟩
  obtain ⟨hd,hu⟩ := Finset.mem_product.mp (sub hj)
  obtain ⟨a,b⟩ := agree j.1 (Finset.mem_range.mp hd) j.2 hu
  have a' : siteRow z j.1 j.2 = row j.1 j.2 := a.symm
  have b' : siteStop z j.1 j.2 = stop j.1 j.2 := b.symm
  cases s <;> simp only [rowCell,a',b']

/-! ## 4. The sum of the pages -/

section Total
variable {m : Menu} {ι : Type} {I : Finset ι} {S : ι → Finset (ℕ × Forest)} {e : ι → Cells}

/-- The page literals added up. No row and no label occurs. -/
def total (I : Finset ι) (e : ι → Cells) : Cells := fun s ↦ collect I fun k ↦ e k s

theorem page_sub (v : Pages (seenRows m) I S) {k : ι} (hk : k ∈ I) :
    S k ⊆ Finset.range 5 ×ˢ m.labels.erase .nil := by
  intro j hj
  have i : j ∈ seenRows m := by
    rw [v.cover]
    exact Finset.mem_biUnion.mpr ⟨k,hk,hj⟩
  exact i

theorem total_eq (v : Pages (seenRows m) I S) (p : ∀ k ∈ I, PageFacts t row stop (S k) (e k)) :
    menuCells m t row stop = total I e :=
  funext fun s ↦ (collect_pages v _).trans (collect_same fun k hk ↦ (p k hk).cell s)

/-- The toll mass of `Growth1324.Lower.Analytic.Slope.Turn.AnchorInterval` is the fourteenth literal. -/
theorem mass_eq (p : ∀ k ∈ I, PageFacts t row stop (S k) (e k)) :
    massCell t I S = total I e .mass :=
  collect_same fun k hk ↦ (p k hk).cell .mass

/-- Five depths for every page of labels. `m.labels` is not evaluated. -/
theorem labelPages {Q : ι → Finset Forest} (v : Pages (m.labels.erase .nil) I Q) :
    Pages (seenRows m) I fun k ↦ Finset.range 5 ×ˢ Q k where
  cover := by
    ext ⟨d,u⟩
    rw [seenRows,v.cover]
    simp only [Finset.mem_product,Finset.mem_biUnion]
    exact ⟨fun ⟨hd,k,hk,hu⟩ ↦ ⟨k,hk,hd,hu⟩,fun ⟨k,hk,hd,hu⟩ ↦ ⟨hd,k,hk,hu⟩⟩
  apart _ hk _ hl n := Finset.disjoint_product.mpr (.inr (v.apart hk hl n))

/-- One page for each depth and each page of labels. -/
theorem depthPages {Q : ι → Finset Forest} (v : Pages (m.labels.erase .nil) I Q) :
    Pages (seenRows m) (Finset.range 5 ×ˢ I) fun p ↦ {p.1} ×ˢ Q p.2 where
  cover := by
    ext ⟨d,u⟩
    rw [seenRows,v.cover]
    simp only [Finset.mem_product,Finset.mem_biUnion,Finset.mem_singleton]
    exact ⟨fun ⟨hd,k,hk,hu⟩ ↦ ⟨(d,k),⟨hd,hk⟩,rfl,hu⟩,
      fun ⟨p,⟨hd,hk⟩,e,hu⟩ ↦ ⟨e ▸ hd,p.2,hk,hu⟩⟩
  apart p hp r hr n := by
    obtain ⟨_,hk⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp)
    obtain ⟨_,hl⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hr)
    refine Finset.disjoint_product.mpr ?_
    by_cases d : p.1 = r.1
    · exact .inr (v.apart hk hl fun k ↦ n (Prod.ext d k))
    exact .inl (Finset.disjoint_singleton.mpr d)

end Total

/-- Taking the finite set of the listed rows gives all five depths paired with the set of labels. -/
theorem rows_finset (us : List Forest) :
    (List.range 5 ×ˢ us).toFinset = Finset.range 5 ×ˢ us.toFinset := by
  ext ⟨d,u⟩
  simp

theorem rows_nodup {us : List Forest} (h : us.Nodup) : (List.range 5 ×ˢ us).Nodup :=
  List.nodup_range.product h

/-! ## 5. The accepted test implies the guards of all prices -/

/-- What a valid contraction says about its twelve cells. -/
theorem contract_ok {F : Factors 8} {a : Terms 8} (h : (contract6 F a).ok = true) (i : Fin 6) :
    (a.val i).ok = true ∧ (a.slope i).ok = true := by
  have x := of_decide_eq_true h i
  simp only [add_ok,mul_ok,Bool.and_eq_true] at x
  exact ⟨x.1.2,x.2.2⟩

/-- A valid tested cell has a valid anchor cell and thirteen valid sums. -/
theorem tested_ok {B : Compact.Cell (12+8)} {c : Cells} {g k : Terms 8}
    (h : (tested B c g k).ok = true) : B.ok = true ∧ (c .stopped).ok = true ∧
      ∀ i, (c (.val i)).ok = true ∧ (c (.slope i)).ok = true := by
  simp only [tested,SeenJoin.lineCell,add_ok,mul_ok,Bool.and_eq_true] at h
  obtain ⟨⟨⟨x,b,_⟩,y⟩,_⟩ := h
  exact ⟨b,y,contract_ok x⟩

/-- Every logarithm cell carries its own guard in its flag, and the tested cell keeps every flag. So
`readyTicks` is no separate obligation once `lineTotal` is accepted. The anchor cell is arbitrary. -/
theorem ready_of_passes {m : Menu} {t : Ticks} {B : Compact.Cell (12+8)}
    {a : ℕ × Forest → Vec (SJet (12+8))} {g k : Terms 8} {e : ℕ → Forest → Terms 8}
    (h : passes (SeenJoin.lineTotal m t B
      (sumTerms (seenRows m) (fun j ↦ (fromTicks t j.1 j.2).toll) a) g e k) = true) :
    readyTicks m t = true := by
  have o := (Bool.and_eq_true_iff.mp h).1
  simp only [SeenJoin.lineTotal,SeenJoin.lineCell,add_ok,mul_ok,Bool.and_eq_true] at o
  obtain ⟨⟨⟨x,_⟩,y⟩,_⟩ := o
  have tolls := of_decide_eq_true (contract_ok x 0).1
  have stops := of_decide_eq_true y
  refine decide_eq_true fun d hd u hu ↦ Bool.and_eq_true_iff.mpr ⟨?_,?_⟩
  · have r := tolls (d,u) (Finset.mem_product.mpr ⟨hd,hu⟩)
    rw [mul_ok,Bool.and_eq_true] at r
    exact (Bool.and_eq_true_iff.mp r.1).2
  have r := of_decide_eq_true (stops d hd) u hu
  rw [mul_ok,Bool.and_eq_true] at r
  exact (Bool.and_eq_true_iff.mp r.1).2

/-- The stopped rows of a site from its jets, for every label in `N`. -/
theorem stopFacts {N : Finset Forest} {z : Arith.Site (SJet (12+8))} (h : JetFacts N z) {d : ℕ}
    (hd : d < 5) {u : Forest} (hu : u ∈ N) :
    TermFacts (termsOf (siteStop z d u)) (eventSource false u d) := by
  have v := ((jetSound (12+8)).exactRel h.site h.red u hu (some d) hd).K
  rw [exact_point] at v
  exact termsBound (F := fun x ↦ (exactModel x (some d) u).K) v

end
end Domino.Motif.Eight.Trajectory.SlopePage

/-! ## 6. The slope half -/

namespace Domino.Motif.Bind
open Finset Forest Eight Eight.Arith Eight.Trajectory Eight.Trajectory.SlopePage Eight.Spatial
noncomputable section

variable {m : Menu} {P : LawPacket m} {ι : Type} {I : Finset ι} {R : ι → Finset (ℕ × Forest)}
  {c : ι → Cells} {z : Arith.Site (SJet (12+8))} {t : Ticks}

/-- THE SPLIT. The cell of `LineHalf.accepted` is computed from the page literals, for every anchor cell. -/
theorem lineOf_pages (pages : Pages (seenRows m) I R)
    (facts : ∀ k ∈ I, PageFacts t (siteRow z) (siteStop z) (R k) (c k))
    (B : Compact.Cell (12+8)) (head : Terms 8) :
    lineOf m t B z (fun d u ↦ termsOf (siteStop z d u)) head =
      tested B (total I c) (termsOf (gammaOf z)) head := by
  rw [← total_eq pages facts]
  exact lineTotal_eq m t B (siteRow z) (siteStop z) (termsOf (gammaOf z)) head

/-- The slope half from pages, for any cell `B` around the anchor total. `accepted` reads the page
literals, `B`, the cells of the fixed line and the head. -/
def LineHalf.ofPagesAt (pages : Pages (seenRows m) I R)
    (facts : ∀ k ∈ I, PageFacts P.rates.rate (siteRow z) (siteStop z) (R k) (c k))
    {N : Finset Forest} (menu : m.labels ⊆ N) (jetFacts : JetFacts N z)
    {B : Compact.Cell (12+8)} (anchorFacts : Bound B (betaV P.law actual.point.2.1))
    {line : Terms 8} (lineRead : termsOf (gammaOf z) = line)
    {head : Terms 8} (headFacts : TermFacts head (tickHead P.rates.rate))
    (accepted : passes (tested B (total I c) line head) = true) : LineHalf P :=
  have ok : passes (lineOf m P.rates.rate B z (fun d u ↦ termsOf (siteStop z d u)) head) = true := by
    rw [lineOf_pages pages facts,lineRead]
    exact accepted
  { ready := ready_of_passes ok
    anchor := B
    anchorFacts := anchorFacts
    N := N
    menu := menu
    jets := z
    jetFacts := jetFacts
    stopped := fun d u ↦ termsOf (siteStop z d u)
    stoppedFacts := fun _ hd _ hu ↦ stopFacts jetFacts (mem_range.mp hd) (menu (mem_erase.mp hu).2)
    head := head
    headFacts := headFacts
    accepted := ok }

/-- The box around the anchor total from the page literals. Its guards come from the accepted test. -/
theorem pagesBox (pages : Pages (seenRows m) I R)
    (facts : ∀ k ∈ I, PageFacts P.rates.rate (siteRow z) (siteStop z) (R k) (c k))
    {line head : Terms 8} (lineRead : termsOf (gammaOf z) = line) {B : Compact.Cell (12+8)}
    (accepted : passes (tested B (total I c) line head) = true) :
    Bound (totalBox (total I c .mass)) (betaV P.law actual.point.2.1) := by
  have ok : passes (lineOf m P.rates.rate B z (fun d u ↦ termsOf (siteStop z d u)) head) = true := by
    rw [lineOf_pages pages facts,lineRead]
    exact accepted
  rw [← mass_eq facts]
  exact betaV_cell P.law P.binds (ready_of_passes ok) pages

/-- THE CONSUMER. The slope half from disjoint pages that cover the listed rows, the record of each page,
jets covering the menu, agreement with the fixed line, the head and one Boolean over literals. `readyTicks` is no premise. -/
def LineHalf.ofPages (pages : Pages (seenRows m) I R)
    (facts : ∀ k ∈ I, PageFacts P.rates.rate (siteRow z) (siteStop z) (R k) (c k))
    {N : Finset Forest} (menu : m.labels ⊆ N) (jetFacts : JetFacts N z)
    {line : Terms 8} (lineRead : termsOf (gammaOf z) = line)
    {head : Terms 8} (headFacts : TermFacts head (tickHead P.rates.rate))
    (accepted : passes (tested (totalBox (total I c .mass)) (total I c) line head) = true) :
    LineHalf P :=
  LineHalf.ofPagesAt pages facts menu jetFacts (pagesBox pages facts lineRead accepted) lineRead
    headFacts accepted

theorem pages_rising (pages : Pages (seenRows m) I R)
    (facts : ∀ k ∈ I, PageFacts P.rates.rate (siteRow z) (siteStop z) (R k) (c k))
    {N : Finset Forest} (menu : m.labels ⊆ N) (jetFacts : JetFacts N z)
    {line : Terms 8} (lineRead : termsOf (gammaOf z) = line)
    {head : Terms 8} (headFacts : TermFacts head (tickHead P.rates.rate))
    (accepted : passes (tested (totalBox (total I c .mass)) (total I c) line head) = true) :
    Join.Rising P.law :=
  (LineHalf.ofPages pages facts menu jetFacts lineRead headFacts accepted).rising

end
end Domino.Motif.Bind
