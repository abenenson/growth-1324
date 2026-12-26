module

public import Growth1324.Lower.Analytic.Slope.Test.PagesTest

/-! # Controls for the slope test from pages

Section 1 is a closed menu of six labels with invented rates and invented short cells, split into one, two
and three pages. Sections 2 to 4 prove the refusals. Section 5 holds terms that must be refused: each pins
part of the error message, and its accepted twin runs at the same transparency.

Nothing here comes from a table. The rows are not the rows of a site, so `smallHalf` keeps that agreement as
a premise next to the facts about the turn. -/
@[expose] public section
namespace Domino.Motif.Bind.PageControls
open Finset Forest Checker.Direct.Cuts
open Eight Eight.Arith Eight.Trajectory Eight.Trajectory.SlopePage Eight.Spatial
noncomputable section
set_option maxRecDepth 4096

/-! ## 1. One menu, three divisions, one final cell -/

def rootOne : Forest := .node .nil .nil
def rootTwo : Forest := .node .nil rootOne
def rootThree : Forest := .node .nil rootTwo
def edge : Forest := .node rootOne .nil
def mixed : Forest := .node rootOne rootOne

def small : Menu where
  labels := {.nil,rootOne,rootTwo,edge,mixed,rootThree}
  empty := by decide +kernel
  singleton := by decide +kernel
  closed := by decide +kernel
  internal := by decide +kernel

/-- `edge` and `mixed` lie below their predecessors, so their tolls are negative. -/
def lift : Forest → ℤ
  | .nil => 0
  | .node .nil f => 25*((nodes f : ℤ)+1)
  | .node (.node _ _) f => 12+30*(nodes f : ℤ)

def madeRate : Ticks := fun b u d ↦
  if u = .nil then baseN else baseN+10^14*(lift u+(d : ℤ)+if b then 0 else 3)

/-- The invented rates satisfy every law of a packet. -/
def packet : LawPacket small where
  rates := ⟨madeRate,fun _ _ ↦ 10^17,fun _ _ ↦ 10^17⟩
  floors := ⟨fun _ _ _ ↦ 0,fun _ _ ↦ 0⟩
  rate_ok := by decide +kernel
  floor_ok := by decide +kernel

def cellOf (n : ℤ) : Compact.Cell (12+8) := ⟨n*10^17,n*10^17+2,true⟩

def jetOf (n : ℤ) : SJet (12+8) :=
  ⟨⟨cellOf n,cellOf (n+1),cellOf (2-n),Compact.Cell.zero,Compact.Cell.zero,Compact.Cell.zero⟩⟩

def madeRow : Rows := fun d u ↦
  ⟨jetOf ((nodes u : ℤ)+(d : ℤ)),jetOf (2*(nodes u : ℤ)),jetOf 3,jetOf ((d : ℤ)+1),
    jetOf (nodes u : ℤ),jetOf (1-(nodes u : ℤ))⟩

def madeStop : Rows := fun d u ↦
  ⟨jetOf 1,jetOf ((nodes u : ℤ)-(d : ℤ)),jetOf ((nodes u : ℤ)+2),jetOf (d : ℤ),
    jetOf (3-(nodes u : ℤ)),jetOf 2⟩

def line : Terms 8 := ⟨fun i ↦ cellOf ((i.val : ℤ)+1),fun i ↦ cellOf (2*(i.val : ℤ)+1)⟩
def head : Terms 8 := ⟨fun i ↦ cellOf ((i.val : ℤ)-3),fun i ↦ cellOf (2-(i.val : ℤ))⟩

/-- The 25 listed rows, by depth and then by label. -/
def every : List (ℕ × Forest) := List.range 5 ×ˢ [rootOne,rootTwo,edge,mixed,rootThree]

def listOne : Fin 1 → List (ℕ × Forest) := ![every]
def listTwo : Fin 2 → List (ℕ × Forest) := ![every.take 11,every.drop 11]
def listThree : Fin 3 → List (ℕ × Forest) :=
  ![every.take 8,(every.drop 8).take 9,every.drop 17]

def cellsOne : Fin 1 → Cells := ![
  literal ![⟨587575337641010632,587575337641010663,true⟩,
    ⟨533841702996518880,533841702996518912,true⟩,
    ⟨472954167915009216,472954167915009247,true⟩,
    ⟨478305875447754260,478305875447754295,true⟩,
    ⟨266920851498259434,266920851498259464,true⟩,
    ⟨-109269462193256382,-109269462193256349,true⟩]
    ![⟨-211292669761665715,-211292669238803273,true⟩,
    ⟨-76254935131818912,-76254934646407387,true⟩,
    ⟨76761231822936711,76761232070688981,true⟩,
    ⟨63311881727376618,63311882076276782,true⟩,
    ⟨594542552405897506,594542552556391371,true⟩,
    ⟨1539944590884358110,1539944591622568325,true⟩]
    ⟨999165226801021664,999165227113451576,true⟩ ⟨281536606665713223865,281536606665713224365,true⟩]

def cellsTwo : Fin 2 → Cells := ![
  literal ![⟨189501827819993192,189501827819993206,true⟩,
    ⟨246295864235284064,246295864235284077,true⟩,
    ⟨237396542836698561,237396542836698576,true⟩,
    ⟨145486076647917346,145486076647917362,true⟩,
    ⟨123147932117642029,123147932117642043,true⟩,
    ⟨-44015751172075849,-44015751172075837,true⟩]
    ![⟨158893819831880258,158893819925422875,true⟩,
    ⟨16165004436662681,16165004632387871,true⟩,
    ⟨38529845590582475,38529845704215426,true⟩,
    ⟨269509588997526470,269509589061949960,true⟩,
    ⟨325647470837717496,325647470912105602,true⟩,
    ⟨745745706203820237,745745706528948693,true⟩]
    ⟨438142743305946070,438142743438413753,true⟩ ⟨129128324602697168668,129128324602697168888,true⟩,
  literal ![⟨398073509821017440,398073509821017457,true⟩,
    ⟨287545838761234816,287545838761234835,true⟩,
    ⟨235557625078310655,235557625078310671,true⟩,
    ⟨332819798799836914,332819798799836933,true⟩,
    ⟨143772919380617405,143772919380617421,true⟩,
    ⟨-65253711021180533,-65253711021180512,true⟩]
    ![⟨-370186489593545973,-370186489164226148,true⟩,
    ⟨-92419939568481593,-92419939278795258,true⟩,
    ⟨38231386232354236,38231386366473555,true⟩,
    ⟨-206197707270149852,-206197706985673178,true⟩,
    ⟨268895081568180010,268895081644285769,true⟩,
    ⟨794198884680537873,794198885093619632,true⟩]
    ⟨561022483495075594,561022483675037823,true⟩ ⟨152408282063016055197,152408282063016055477,true⟩]

def cellsThree : Fin 3 → Cells := ![
  literal ![⟨104322069857887838,104322069857887848,true⟩,
    ⟨162722814558411370,162722814558411380,true⟩,
    ⟨160252748185233944,160252748185233955,true⟩,
    ⟨76378245307093467,76378245307093478,true⟩,
    ⟨81361407279205683,81361407279205694,true⟩,
    ⟨-27943824550794374,-27943824550794365,true⟩]
    ![⟨166568396428216641,166568396476967307,true⟩,
    ⟨19801770300731635,19801770437987324,true⟩,
    ⟨26009282058035465,26009282141493838,true⟩,
    ⟨236793885336096067,236793885384962353,true⟩,
    ⟨224270725340659256,224270725384872783,true⟩,
    ⟨498965169146337512,498965169381882071,true⟩]
    ⟨322085137700193154,322085137795845015,true⟩ ⟨94839038138531033601,94839038138531033761,true⟩,
  literal ![⟨291212890798738765,291212890798738775,true⟩,
    ⟨247148842090457910,247148842090457920,true⟩,
    ⟨215243683277412411,215243683277412422,true⟩,
    ⟨239386364179313946,239386364179313958,true⟩,
    ⟨123574421045228953,123574421045228962,true⟩,
    ⟨-51826526619424823,-51826526619424810,true⟩]
    ![⟨-155983443781941341,-155983443585748819,true⟩,
    ⟨-45246298320574126,-45246298140561015,true⟩,
    ⟨34934400405246081,34934400497732227,true⟩,
    ⟨-25738452982948074,-25738452876762095,true⟩,
    ⟨265307975318944515,265307975379746861,true⟩,
    ⟨706107239545759535,706107239820738351,true⟩]
    ⟨353359815129083218,353359815238598999,true⟩ ⟨105097870238298835328,105097870238298835508,true⟩,
  literal ![⟨192040376984384029,192040376984384040,true⟩,
    ⟨123970046347649600,123970046347649612,true⟩,
    ⟨97457736452362861,97457736452362870,true⟩,
    ⟨162541265961346847,162541265961346859,true⟩,
    ⟨61985023173824798,61985023173824808,true⟩,
    ⟨-29499111023037185,-29499111023037174,true⟩]
    ![⟨-221877622407941015,-221877622130021761,true⟩,
    ⟨-50810407111976421,-50810406943833696,true⟩,
    ⟨15817549359655165,15817549431462916,true⟩,
    ⟨-147743550625771375,-147743550431923476,true⟩,
    ⟨104963851746293735,104963851791771727,true⟩,
    ⟨334872182192261063,334872182419947903,true⟩]
    ⟨323720273971745292,323720274079007562,true⟩ ⟨81599698288883354936,81599698288883355096,true⟩]

theorem split_pages {n : ℕ} {L : Fin n → List (ℕ × Forest)}
    (cover : seenRows small = univ.biUnion fun k ↦ (L k).toFinset)
    (apart : ∀ k l, k ≠ l → Disjoint (L k).toFinset (L l).toFinset) :
    Pages (seenRows small) univ fun k ↦ (L k).toFinset :=
  ⟨cover,fun k _ l _ n ↦ apart k l n⟩

theorem pagesOne : Pages (seenRows small) univ fun k ↦ (listOne k).toFinset :=
  split_pages (by decide +kernel) (by decide +kernel)
theorem pagesTwo : Pages (seenRows small) univ fun k ↦ (listTwo k).toFinset :=
  split_pages (by decide +kernel) (by decide +kernel)
theorem pagesThree : Pages (seenRows small) univ fun k ↦ (listThree k).toFinset :=
  split_pages (by decide +kernel) (by decide +kernel)

theorem distinctOne : ∀ k, (listOne k).Nodup := by
  decide +kernel
theorem distinctTwo : ∀ k, (listTwo k).Nodup := by
  decide +kernel
theorem distinctThree : ∀ k, (listThree k).Nodup := by
  decide +kernel

theorem testOne : ∀ k, pageTest madeRate madeRow madeStop (listOne k) (cellsOne k) = true := by
  decide +kernel
theorem testTwo : ∀ k, pageTest madeRate madeRow madeStop (listTwo k) (cellsTwo k) = true := by
  decide +kernel
theorem testThree : ∀ k, pageTest madeRate madeRow madeStop (listThree k) (cellsThree k) = true := by
  decide +kernel

theorem factsOne (k : Fin 1) :
    PageFacts madeRate madeRow madeStop (listOne k).toFinset (cellsOne k) :=
  pageOfTest (distinctOne k) rfl (testOne k)
theorem factsTwo (k : Fin 2) :
    PageFacts madeRate madeRow madeStop (listTwo k).toFinset (cellsTwo k) :=
  pageOfTest (distinctTwo k) rfl (testTwo k)
theorem factsThree (k : Fin 3) :
    PageFacts madeRate madeRow madeStop (listThree k).toFinset (cellsThree k) :=
  pageOfTest (distinctThree k) rfl (testThree k)

/-- One slot of one page alone, as a separate theorem would state it. -/
theorem oneSlot : listCell (fun j ↦ rowCell madeRate madeRow madeStop j .stopped) (listThree 1) =
    ⟨353359815129083218,353359815238598999,true⟩ := by
  decide +kernel

/-- The final cell from page literals and the fixed terms `line` and `head`. -/
abbrev fromPages {n : ℕ} (e : Fin n → Cells) : Compact.Cell (12+8) :=
  tested (totalBox (total univ e .mass)) (total univ e) line head

def finalCell : Compact.Cell (12+8) := ⟨3977930535916609422,171423851647580811213,true⟩

theorem finalOne : fromPages cellsOne = finalCell := by
  decide +kernel
theorem finalTwo : fromPages cellsTwo = finalCell := by
  decide +kernel
theorem finalThree : fromPages cellsThree = finalCell := by
  decide +kernel

theorem finalPasses : passes finalCell = true := by
  decide +kernel

/-- The cell of `lineTotal` over the finite menu, with the rows `madeRow` and `madeStop`. -/
abbrev direct : Compact.Cell (12+8) :=
  SeenJoin.lineTotal small madeRate (totalBox (massCell madeRate {()} fun _ ↦ seenRows small))
    (sumTerms (seenRows small) (fun j ↦ (fromTicks madeRate j.1 j.2).toll)
      fun j ↦ madeRow j.1 j.2) line (fun d u ↦ termsOf (madeStop d u)) head

/-- The unpaged evaluation, by the kernel and without any theorem about pages. -/
theorem finalDirect : direct = finalCell := by
  decide +kernel

/-- The same equality from the theorems, for any division of this menu. -/
theorem finalAny {ι : Type} {I : Finset ι} {R : ι → Finset (ℕ × Forest)} {e : ι → Cells}
    (v : Pages (seenRows small) I R)
    (p : ∀ k ∈ I, PageFacts madeRate madeRow madeStop (R k) (e k)) :
    tested (totalBox (total I e .mass)) (total I e) line head = finalCell := by
  rw [← finalDirect,← mass_eq p,← total_eq v p,direct,lineTotal_eq]
  have a : massCell madeRate I R = massCell madeRate {()} fun _ ↦ seenRows small :=
    (collect_pages v _).symm.trans (collect_pages (onePage _) _)
  rw [a]

/-- The slope half of the invented packet. All tests over the menu are discharged. What is left is the
agreement of the invented rows with a site, and the facts about the actual turn. -/
def smallHalf {z : Arith.Site (SJet (12+8))}
    (agree : RowsAgree z (small.labels.erase .nil) madeRow madeStop)
    {N : Finset Forest} (menu : small.labels ⊆ N) (jets : JetFacts N z)
    (lineRead : termsOf (gammaOf z) = line) (headFacts : TermFacts head (tickHead madeRate)) :
    LineHalf packet :=
  LineHalf.ofPages pagesThree (fun k hk ↦ (factsThree k).toSite agree (page_sub pagesThree hk))
    menu jets lineRead headFacts ((congrArg passes finalThree).trans finalPasses)

/-! ## 2. Divisions that are refused -/

section Pages
variable {α ι : Type} [DecidableEq α] {rows : Finset α} {I : Finset ι} {R : ι → Finset α}
  {k l : ι} {j : α}

theorem missing_row (hj : j ∈ rows) (no : ∀ k ∈ I, j ∉ R k) : ¬ Pages rows I R := by
  intro c
  rw [c.cover] at hj
  obtain ⟨k,hk,h⟩ := mem_biUnion.mp hj
  exact no k hk h

theorem missing_page [DecidableEq ι] (c : Pages rows I R) (hk : k ∈ I) (ne : (R k).Nonempty) :
    ¬ Pages rows (I.erase k) R := by
  obtain ⟨j,hj⟩ := ne
  refine missing_row (j := j) ?_ fun l hl h ↦ ?_
  · rw [c.cover]
    exact mem_biUnion.mpr ⟨k,hk,hj⟩
  obtain ⟨no,hl⟩ := mem_erase.mp hl
  exact disjoint_left.mp (c.apart hl hk no) h hj

theorem shared_row (hk : k ∈ I) (hl : l ∈ I) (no : k ≠ l) (a : j ∈ R k) (b : j ∈ R l) :
    ¬ Pages rows I R := fun c ↦ disjoint_left.mp (c.apart hk hl no) a b

theorem repeated_page (hk : k ∈ I) (hl : l ∈ I) (no : k ≠ l) (same : R k = R l)
    (ne : (R k).Nonempty) : ¬ Pages rows I R := by
  obtain ⟨j,hj⟩ := ne
  exact shared_row hk hl no hj (same ▸ hj)

theorem foreign_row (hk : k ∈ I) (a : j ∈ R k) (no : j ∉ rows) : ¬ Pages rows I R := by
  intro c
  rw [c.cover] at no
  exact no (mem_biUnion.mpr ⟨k,hk,a⟩)

end Pages

/-- A row of the empty label is never a listed row, for every menu. -/
theorem empty_label {m : Menu} {ι : Type} {I : Finset ι} {R : ι → Finset (ℕ × Forest)} {k : ι} {d : ℕ}
    (hk : k ∈ I) (a : (d,Forest.nil) ∈ R k) : ¬ Pages (seenRows m) I R :=
  foreign_row hk a fun h ↦ (mem_erase.mp (mem_product.mp h).2).1 rfl

/-- Pages 0 and 1 without page 2. -/
def listMissing : Fin 2 → List (ℕ × Forest) := ![listThree 0,listThree 1]
def cellsMissing : Fin 2 → Cells := ![cellsThree 0,cellsThree 1]
/-- Page 2 twice. -/
def listRepeated : Fin 4 → List (ℕ × Forest) := ![listThree 0,listThree 1,listThree 2,listThree 2]
def cellsRepeated : Fin 4 → Cells := ![cellsThree 0,cellsThree 1,cellsThree 2,cellsThree 2]
/-- The ninth row in pages 0 and 1. -/
def listShared : Fin 3 → List (ℕ × Forest) := ![every.take 9,listThree 1,listThree 2]
/-- A row of the empty label as a fourth page. -/
def listEmpty : Fin 4 → List (ℕ × Forest) :=
  ![listThree 0,listThree 1,listThree 2,[(0,Forest.nil)]]

theorem missing_refused : ¬ Pages (seenRows small) univ fun k ↦ (listMissing k).toFinset :=
  missing_row (j := (4,rootThree)) (by decide +kernel) (by decide +kernel)
theorem repeated_refused : ¬ Pages (seenRows small) univ fun k ↦ (listRepeated k).toFinset :=
  repeated_page (k := 2) (l := 3) (mem_univ _) (mem_univ _) (by decide) rfl
    ⟨(4,rootThree),by decide +kernel⟩
theorem shared_refused : ¬ Pages (seenRows small) univ fun k ↦ (listShared k).toFinset :=
  shared_row (k := 0) (l := 1) (j := (1,mixed)) (mem_univ _) (mem_univ _) (by decide)
    (by decide +kernel) (by decide +kernel)
theorem empty_refused : ¬ Pages (seenRows small) univ fun k ↦ (listEmpty k).toFinset :=
  empty_label (k := 3) (d := 0) (mem_univ _) (by decide +kernel)

/-- The final test does not see these mistakes: it accepts the literals of the first two divisions,
although every single page record is right. Only `Pages` refuses them. -/
theorem test_is_blind : passes (fromPages cellsMissing) = true ∧
    passes (fromPages cellsRepeated) = true := by
  decide +kernel

/-! ## 3. Literals that are refused -/

section Literals
variable {t : Ticks} {row stop : Rows} {R : Finset (ℕ × Forest)} {c c' : Cells}

/-- A page has one record only. -/
theorem only_literal (h : PageFacts t row stop R c) (k : PageFacts t row stop R c') : c = c' :=
  funext fun s ↦ (h.cell s).symm.trans (k.cell s)

/-- One literal moved by whole units of 1e-20. -/
def shifted (c : Cells) (s : Slot) (a b : ℤ) : Cells :=
  Function.update c s ⟨(c s).lo+a,(c s).hi+b,(c s).ok⟩

theorem changed_literal (h : PageFacts t row stop R c) (s : Slot) {a b : ℤ} (n : a ≠ 0 ∨ b ≠ 0) :
    ¬ PageFacts t row stop R (shifted c s a b) := by
  intro k
  have e := congrFun (only_literal h k) s
  rw [shifted,Function.update_self] at e
  have l : (c s).lo = (c s).lo+a := congrArg Compact.Cell.lo e
  have r : (c s).hi = (c s).hi+b := congrArg Compact.Cell.hi e
  omega

/-- An invalid literal in any slot of any page, whatever the numbers are, makes the final test false. -/
theorem invalid_page {ι : Type} {I : Finset ι} {e : ι → Cells} {k : ι} (hk : k ∈ I) (s : Slot)
    (bad : (e k s).ok = false) (g h : Terms 8) :
    passes (tested (totalBox (total I e .mass)) (total I e) g h) = false := by
  have o : (total I e s).ok ≠ true := fun y ↦ by
    have x : (e k s).ok = true := of_decide_eq_true y k hk
    rw [bad] at x
    exact Bool.false_ne_true x
  refine Bool.eq_false_iff.mpr fun y ↦ o ?_
  obtain ⟨a,b,d⟩ := tested_ok (Bool.and_eq_true_iff.mp y).1
  cases s with
  | val i => exact (d i).1
  | slope i => exact (d i).2
  | stopped => exact b
  | mass => exact (Bool.and_eq_true_iff.mp a).1

/-- With a noninverted toll interval strictly below zero, the signed sum has a smaller upper end than the toll mass. So it
is no record of the page. -/
theorem signed_mass {j : ℕ × Forest} (hj : j ∈ R) (neg : (fromTicks t j.1 j.2).toll.hi < 0)
    (proper : (fromTicks t j.1 j.2).toll.lo ≤ (fromTicks t j.1 j.2).toll.hi) :
    ¬ PageFacts t row stop R
      (Function.update c .mass (collect R fun j ↦ (fromTicks t j.1 j.2).toll)) := by
  intro h
  have e := h.cell .mass
  rw [Function.update_self] at e
  have u : ∑ i ∈ R, (absCell (fromTicks t i.1 i.2).toll).hi =
      ∑ i ∈ R, (fromTicks t i.1 i.2).toll.hi := congrArg Compact.Cell.hi e
  have l : ∑ i ∈ R, (fromTicks t i.1 i.2).toll.hi <
      ∑ i ∈ R, (absCell (fromTicks t i.1 i.2).toll).hi := by
    refine sum_lt_sum (fun i _ ↦ le_max_right _ _) ⟨j,hj,lt_max_of_lt_left ?_⟩
    omega
  exact l.ne u.symm

end Literals

/-- Every literal of every page, moved up or down by one unit at either end. -/
theorem unit_refused (k : Fin 3) (s : Slot) :
    pageTest madeRate madeRow madeStop (listThree k) (shifted (cellsThree k) s 1 0) = false ∧
    pageTest madeRate madeRow madeStop (listThree k) (shifted (cellsThree k) s (-1) 0) = false ∧
    pageTest madeRate madeRow madeStop (listThree k) (shifted (cellsThree k) s 0 1) = false ∧
    pageTest madeRate madeRow madeStop (listThree k) (shifted (cellsThree k) s 0 (-1)) = false := by
  have r {a b : ℤ} (n : a ≠ 0 ∨ b ≠ 0) :
      pageTest madeRate madeRow madeStop (listThree k) (shifted (cellsThree k) s a b) = false :=
    Bool.eq_false_iff.mpr fun ok ↦
      changed_literal (factsThree k) s n (pageOfTest (distinctThree k) rfl ok)
  exact ⟨r (.inl (by decide)),r (.inl (by decide)),r (.inr (by decide)),r (.inr (by decide))⟩

/-- On page 0, raise each lower end in turn by one unit and evaluate without the uniqueness theorem. -/
theorem unit_evaluated : (slots.all fun s ↦
    !pageTest madeRate madeRow madeStop (listThree 0) (shifted (cellsThree 0) s 1 0)) = true := by
  decide +kernel

/-- Literals of two different pages exchanged. The sum over pages is the same, so again only the page
records refuse it. -/
theorem exchanged_refused :
    ¬ PageFacts madeRate madeRow madeStop (listThree 0).toFinset (cellsThree 1) ∧
    ¬ PageFacts madeRate madeRow madeStop (listThree 1).toFinset (cellsThree 0) ∧
    fromPages ![cellsThree 1,cellsThree 0,cellsThree 2] = finalCell := by
  have n : cellsThree 0 .mass ≠ cellsThree 1 .mass := by decide +kernel
  exact ⟨fun h ↦ n (congrFun (only_literal (factsThree 0) h) .mass),
    fun h ↦ n (congrFun (only_literal h (factsThree 1)) .mass),by decide +kernel⟩

/-- One flag of one literal cleared, for every slot. The numbers stay right. -/
def cleared (s : Slot) : Fin 3 → Cells := ![cellsThree 0,
  Function.update (cellsThree 1) s ⟨(cellsThree 1 s).lo,(cellsThree 1 s).hi,false⟩,cellsThree 2]

theorem flag_refused (s : Slot) : passes (fromPages (cleared s)) = false := by
  have e : cleared s 1 s = ⟨(cellsThree 1 s).lo,(cellsThree 1 s).hi,false⟩ :=
    Function.update_self s _ (cellsThree 1)
  exact invalid_page (mem_univ 1) s (congrArg Compact.Cell.ok e) line head

/-- The third row of the menu has a negative toll, and every page has such a row. -/
theorem negative_tolls : (fromTicks madeRate 0 edge).toll.hi < 0 ∧
    ∀ k, ∃ j ∈ (listThree k).toFinset, (fromTicks madeRate j.1 j.2).toll.hi < 0 ∧
      (fromTicks madeRate j.1 j.2).toll.lo ≤ (fromTicks madeRate j.1 j.2).toll.hi := by
  decide +kernel

/-- The toll mass without absolute values is refused on every page, whatever the other literals are. -/
theorem signed_refused (k : Fin 3) (c : Cells) :
    ¬ PageFacts madeRate madeRow madeStop (listThree k).toFinset
      (Function.update c .mass (collect (listThree k).toFinset
        fun j ↦ (fromTicks madeRate j.1 j.2).toll)) := by
  obtain ⟨_,hj,neg,proper⟩ := negative_tolls.2 k
  exact signed_mass hj neg proper

/-- A page record that was never supplied and reads as zero. -/
def absent : Cells := fun _ ↦ Compact.Cell.zero

/-- The final test accepts a zero in place of page 2, but its page record fails.
`LineHalf.ofPages` requires correct sums for every page through its premise `facts`. -/
theorem absent_page : passes (fromPages ![cellsThree 0,cellsThree 1,absent]) = true ∧
    ¬ PageFacts madeRate madeRow madeStop (listThree 2).toFinset absent := by
  have n : cellsThree 2 .mass ≠ absent .mass := by decide +kernel
  exact ⟨by decide +kernel,fun h ↦ n (congrFun (only_literal (factsThree 2) h) .mass)⟩

/-- A store that returns the zero row for the first listed row. -/
def holed : Rows := fun d u ↦ if d = 0 ∧ u = rootOne then Vec.zero else madeRow d u

theorem absent_row : pageTest madeRate holed madeStop (listThree 0) (cellsThree 0) = false := by
  decide +kernel

/-- `RowsAgree` accepts a default row only where the site has that same value.
This checks agreement of values. It cannot distinguish a stored zero from a default zero. -/
theorem default_row {z : Arith.Site (SJet (12+8))} {N : Finset Forest} {row stop : Rows}
    (agree : RowsAgree z N row stop) {d : ℕ} (hd : d < 5) {u : Forest} (hu : u ∈ N)
    (hole : row d u = Vec.zero) : rowAt z 0 d u = Vec.zero :=
  (agree d hd u hu).1.symm.trans hole

/-! ## 4. The sign of the total -/

/-- A lower end of zero is never accepted. -/
theorem zero_lower {p : ℕ} (h : ℤ) (b : Bool) : passes (⟨0,h,b⟩ : Compact.Cell p) = false := by
  simp [passes]

/-- The pages with one stopped literal lowered, so that the total starts exactly at 0, or at 1e-20. -/
def lowered (a : ℤ) : Fin 3 → Cells :=
  ![shifted (cellsThree 0) .stopped (a-finalCell.lo) (a-finalCell.lo),cellsThree 1,cellsThree 2]

theorem edge_of_zero :
    fromPages (lowered 0) = ⟨0,167445921111664201791,true⟩ ∧ passes (fromPages (lowered 0)) = false ∧
    fromPages (lowered 1) = ⟨1,167445921111664201792,true⟩ ∧ passes (fromPages (lowered 1)) = true := by
  decide +kernel

/-! ## 5. Refused terms -/

/-- The interface of the stored rows. It is accepted as it stands. -/
def RowsRight (z : Arith.Site (SJet (12+8))) (N : Finset Forest) (row stop : Rows) : Prop :=
  ∀ d < 5, ∀ u ∈ N, row d u = rowAt z 0 d u ∧ stop d u = (states z u (some d)).K

example {t : Ticks} {row stop : Rows} {R : Finset (ℕ × Forest)} {c : Cells}
    (h : PageFacts t row stop R c) {z : Arith.Site (SJet (12+8))} {N : Finset Forest}
    (rows : RowsRight z N row stop) (sub : R ⊆ range 5 ×ˢ N) :
    PageFacts t (siteRow z) (siteStop z) R c := h.toSite rows sub

section Law
variable {m : Menu} {P Q : LawPacket m} {ι : Type} {I : Finset ι} {R : ι → Finset (ℕ × Forest)}
  {c : ι → Cells} {z y : Arith.Site (SJet (12+8))} {N : Finset Forest} {g k : Terms 8}

example (pages : Pages (seenRows m) I R)
    (facts : ∀ k ∈ I, PageFacts P.rates.rate (siteRow z) (siteStop z) (R k) (c k))
    (menu : m.labels ⊆ N) (jetFacts : JetFacts N z) (lineRead : termsOf (gammaOf z) = g)
    (headFacts : TermFacts k (tickHead P.rates.rate))
    (accepted : passes (tested (totalBox (total I c .mass)) (total I c) g k) = true) :
    Join.Rising P.law := by
  with_reducible exact pages_rising pages facts menu jetFacts lineRead headFacts accepted

/-- error: Application type mismatch: The argument
  facts
-/
#guard_msgs (substring := true) in
example (pages : Pages (seenRows m) I R)
    (facts : ∀ k ∈ I, PageFacts Q.rates.rate (siteRow z) (siteStop z) (R k) (c k))
    (menu : m.labels ⊆ N) (jetFacts : JetFacts N z) (lineRead : termsOf (gammaOf z) = g)
    (headFacts : TermFacts k (tickHead P.rates.rate))
    (accepted : passes (tested (totalBox (total I c .mass)) (total I c) g k) = true) :
    Join.Rising P.law := by
  with_reducible exact pages_rising pages facts menu jetFacts lineRead headFacts accepted

/-- error: Application type mismatch: The argument
  jetFacts
-/
#guard_msgs (substring := true) in
example (pages : Pages (seenRows m) I R)
    (facts : ∀ k ∈ I, PageFacts P.rates.rate (siteRow z) (siteStop z) (R k) (c k))
    (menu : m.labels ⊆ N) (jetFacts : JetFacts N y) (lineRead : termsOf (gammaOf z) = g)
    (headFacts : TermFacts k (tickHead P.rates.rate))
    (accepted : passes (tested (totalBox (total I c .mass)) (total I c) g k) = true) :
    Join.Rising P.law := by
  with_reducible exact pages_rising pages facts menu jetFacts lineRead headFacts accepted

end Law

end
end Domino.Motif.Bind.PageControls
