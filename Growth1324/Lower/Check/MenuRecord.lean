module

public import Growth1324.Lower.Finite.Labels.LabelTree
public import Growth1324.Lower.Check.AssembledRecord

/-! # The finite record at the real menu

`finite80_of_parts` with the menu, the code map and the tree filled in. The premises `codes_eq`, `shape` and
`cover` are gone. Those that speak of all labels speak of places here, so that they can be tested in ranges. All
other premises are copied as they stand, and none of them is supplied here. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.Bind.Rule.Real
open Finset Forest Predictor Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
open Checker.Direct.Chart (RowsPaid wholeOk legal_of)
open Assembly
noncomputable section

/-- The labels of a sheet are labels of the menu, by places. -/
theorem listed_menu {S lo hi : ℕ} {l : List Code} {s : Copy.Sheet S lo hi l}
    (h : ∀ e ∈ s.rows, ∃ i < 60000, digits (label i) = e.label) :
    ∀ e ∈ s.rows, ∃ f ∈ menu.labels, digits f = e.label := fun e he ↦
  have ⟨i,hi,eq⟩ := h e he
  ⟨label i,label_mem hi,eq⟩

variable {ps : List (Code × Mark)} {S lo hi : ℕ} {r : ℝ}

/-- **The finite record at the real menu.** -/
def finiteRecord (P : LawPacket menu) (whole : wholeOk ps = true) {n : ℕ}
    (paid : RowsPaid ps (1000000/11000001) (11000001/1000000-joint (1000000/11000001) [] []) 0 n)
    (size : ps.length ≤ n) (inside : ∀ i : Fin ps.length, RangeLaw (ps.get i).2.x (ps.get i).2.y)
    (root : SmallRoot Join.grid r) (factors : floorTest S lo hi = true)
    (s : Copy.Sheet S lo hi (sourceCodes ps)) (seed : Fin (sourceCodes ps).length)
    (empty : (ps.get (home seed)).1 = []) (pos : 0 < (markOf seed).budget)
    (listed : ∀ e ∈ s.rows, ∃ i < 60000, digits (label i) = e.label)
    (live : ∀ i, s.rows[i].label = [1] → 0 < budgetOf s seed (some i))
    {t : Rule.PickTable ℕ} (found : t.pickOk (numbered s) = true)
    {q : Params} (grid : q.g = Join.grid) {k : ℕ} (box : rootOK q k = true)
    {shelf : Shelf} (boxes : shelf.ok q = true) {T : RunTable} (paths : PathLaw shelf.read (picksOf s) T)
    (keep : ∀ p, tick (T.keep p) ≤ coefficient Join.grid r p)
    (keep_nn : Places (fun i ↦ 0 ≤ T.keep (widths (label i))) 0 60000)
    (D : Fin 80 → SiteData ps.length)
    (start : ∀ a, Rule.StartLaw (D a).chain (D a).empty) (first : ∀ a, 0 ≤ (D a).empty 0)
    (safe : ∀ a, Places (fun i ↦ ∀ mode : Bool, ∀ d ∈ range 5,
      0 ≤ ((D a).floors P.rates).slack mode (label i) d) 1 60000)
    (rows : ∀ a, Places (fun i ↦ Rule.rowOk ((D a).floors P.rates) (D a).kept (label i) = true) 0 60000)
    (falls : ∀ a, Places (fun i ↦ Rule.fallOk ((D a).floors P.rates) (label i) = true) 0 60000)
    (pay : ∀ a, ∀ i : Fin ps.length, PayLaw (D a).power (shift (ps.get i).2.x (ps.get i).2.y a)
      ((D a).point i) ((D a).expo i) ((D a).discount i))
    (bills : ∀ a, BillLaw (picksOf s) none (budgetOf s seed) (fun t ↦ (D a).discount (home (sourceOf s seed t)))
      T (D a).chain (D a).bills)
    (walks : ∀ a, ∀ mode : Bool, tree.walk P.rates ((D a).floors P.rates) (D a).chain ((D a).charges widths t T)
      mode (none,[]) = true) :
    Finite80 P (assignmentOf s seed root (floors_of_test root factors) (legal_of whole) empty pos
      (listed_menu listed) live) (xAt s seed) (yAt s seed) r :=
  finite80_of_parts P whole paid size inside root factors s seed empty pos (listed_menu listed) live menu_codes
    found grid box boxes paths keep (forall_places.mpr keep_nn) tree_grows tree_cover D start first
    (fun a ↦ nonempty_places.mpr (safe a)) (fun a ↦ forall_places.mpr (rows a))
    (fun a ↦ forall_places.mpr (falls a)) pay bills walks

end
end Domino.Motif.Bind.Rule.Real
