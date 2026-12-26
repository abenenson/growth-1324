module

public import Growth1324.Lower.Finite.Labels.LabelTree
public import Growth1324.Lower.Analytic.Slope.Test.PagesTest
public import Growth1324.Lower.FiniteHalf
public import Tests.Lower.Samples.TargetTableJoin

/-! # The consumers of the menu, the pages and the tree

Here the statements of `Growth1324.Lower.Finite.Labels.Menu` and `Growth1324.Lower.Finite.Labels.LabelTree` are put
into the places where they are asked for: the slope half from pages, and the site law from one walk. Each premise
about the page partition and tree structure is filled in. The cell facts and the numerical tests remain hypotheses. -/
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real
open Finset Forest Predictor Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
open Eight Eight.Arith Eight.Trajectory Eight.Trajectory.SlopePage Eight.Spatial
noncomputable section

/-! ## The slope half -/

/-- Pages of rows for the slope half: five depths for each page of at most `w` labels. -/
theorem row_pages {w : ℕ} (pos : 0 < w) : Pages (seenRows menu) (range (59999/w+1)) fun k ↦
    range 5 ×ˢ labelsIn (pageCut w k) (pageCut w (k+1)) := labelPages (menu_pages pos)

/-- One page for each depth and each page of at most `w` labels. -/
theorem depth_pages {w : ℕ} (pos : 0 < w) : Pages (seenRows menu) (range 5 ×ˢ range (59999/w+1)) fun p ↦
    {p.1} ×ˢ labelsIn (pageCut w p.2) (pageCut w (p.2+1)) := depthPages (menu_pages pos)

/-- All five depths together on each page, with cuts at multiples of `w` clipped to [1,60000]. -/
theorem row_word_pages {w : ℕ} (pos : 0 < w) : Pages (seenRows menu) (range (59999/w+1)) fun k ↦
    range 5 ×ˢ labelsIn (wordCut w k) (wordCut w (k+1)) := labelPages (word_pages pos)

/-- **The slope half at the real menu**, with its page partition supplied and the page facts assumed. -/
def lineHalf {P : LawPacket menu} {w : ℕ} (pos : 0 < w) {c : ℕ × ℕ → Cells} {z : Arith.Site (SJet (12+8))}
    (facts : ∀ p ∈ range 5 ×ˢ range (59999/w+1), PageFacts P.rates.rate (siteRow z) (siteStop z)
      ({p.1} ×ˢ labelsIn (pageCut w p.2) (pageCut w (p.2+1))) (c p))
    (jetFacts : JetFacts menu.labels z) {line : Terms 8} (lineRead : termsOf (gammaOf z) = line)
    {head : Terms 8} (headFacts : TermFacts head (tickHead P.rates.rate))
    (accepted : passes (tested (totalBox (total (range 5 ×ˢ range (59999/w+1)) c .mass))
      (total (range 5 ×ˢ range (59999/w+1)) c) line head) = true) : LineHalf P :=
  LineHalf.ofPages (depth_pages pos) facts subset_rfl jetFacts lineRead headFacts accepted

/-- The rows of a page as a list without repetitions. -/
theorem page_list {a b : ℕ} (hb : b ≤ 60000) : (List.range 5 ×ˢ listIn a b).toFinset = range 5 ×ˢ labelsIn a b ∧
    (List.range 5 ×ˢ listIn a b).Nodup :=
  ⟨by rw [rows_finset,list_finset],rows_nodup (list_nodup hb)⟩

/-! ## The site law -/

/-- **A site at the real menu**, with the tree filled in. The two premises about it are gone. -/
theorem site_of_tree {κ : Type} {B : Prices κ} {A : Assignment menu B} {P : LawPacket menu} {x y : κ → ℝ} {g : ℕ}
    {r : ℝ} (Z : Shared P A x y g r) {a : Fin 80} {Q : SiteTable κ}
    (floors : FloorLaw menu Q.floors) (chain : ChainLaw menu P.rates Q.floors Q.chain)
    (pay : ∀ i, PayLaw Q.power (shift (Z.xN i) (Z.yN i) a) (Q.point i) (Q.expo i) (Q.discount i))
    (bills : BillLaw Z.picks A.seed Z.budget Q.discount Z.runs Q.chain Q.bills)
    (low : Places (fun i ↦ 0 ≤ Q.floors.lower (label i) 0) 0 60000)
    (keep : Places (fun i ↦ 0 ≤ Z.runs.keep (Z.codes (label i))) 0 60000)
    {ch : Forest → List (ℤ × ℤ)}
    (charges : ∀ q ∈ menu.labels, Charged Z.codes Z.picks Z.runs Q.chain Q.bills q (ch q))
    (walks : ∀ mode : Bool, tree.walk P.rates Q.floors Q.chain ch mode (none,[]) = true) :
    SiteLaw Z a (tableBy Q P.rates ch) :=
  site_of_walk Z floors chain pay bills (forall_places.mpr low) (forall_places.mpr keep) charges tree_grows
    tree_cover walks

/-! ## The premises of the finite record, word for word

`finite80_of_parts` asks for these with `m := menu`, `codes := widths` and `tree := tree`. -/

section Record

/-- The premises `codes_eq`, `shape` and `cover`, and the extra bound `size` of 18 nodes on each label. -/
structure MenuParts (m : Menu) (codes : Forest → Code) (tree : Rule.Grove) : Prop where
  codes_eq : ∀ f ∈ m.labels, codes f = Context.code f
  shape : tree.grows .nil = true
  cover : ∀ p ∈ m.labels, p ≠ .nil → p ∈ tree.labels
  size : ∀ u ∈ m.labels, nodes u ≤ 18

/-- **They hold for the real menu.** -/
theorem menu_parts : MenuParts menu widths tree := ⟨menu_codes,tree_grows,tree_cover,menu_nodes⟩

end Record

end
end Domino.Motif.Bind.Rule.Real
