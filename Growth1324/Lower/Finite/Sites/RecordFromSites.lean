module

public import Growth1324.Lower.Finite.Sites.SiteRecord

/-! # The finite record from eighty site records and walks in parts

`finite80_of_records` applies `finite80_of_parts`. It makes two changes in the
premises, and one in its conclusion.

* A site is a `SiteRecord`, so its three columns come with their tests of presence.
* The walks are made over places. The top tree is walked once for each site and mode, and each part is walked
  on its own from a stored entry state.
* The conclusion also says that every slack and floor row read at a label of the menu is a stored word.

The shape of the tree, the places of the labels, the shared index and the shared columns (`rate`, `upper`,
`keep`) do not depend on the site. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.Bind.Rule
open Checker Checker.Direct

/-- All that a site reads at the label `f`: a slack for each mode, a kept row where the index asks for one, and
the empty row. Each number is a positive stored word at the place named here. -/
def SiteRecord.Stored {t : KeptIndex} {rows n : ℕ} (D : SiteRecord t rows n) (place : Forest → Option ℕ)
    (f : Forest) : Prop :=
  ∃ i < t.size, place f = some i ∧
    (∀ b, (D.data place).slack b f = ((bif b then D.masked.word i else D.exact.word i : ℕ) : ℤ) ∧
      0 < (D.data place).slack b f) ∧
    ((¬t.Target i ∧ (D.data place).kept f = none) ∨
      (t.Target i ∧ ∃ k < rows, t.targets[k]? = some i ∧
        (D.data place).kept f = some (fun d ↦ D.kept.value (5*k+d)) ∧ ∀ d < 5, 0 < D.kept.value (5*k+d))) ∧
    ∀ d < 5, (D.data place).empty d = D.kept.value d ∧ 0 < (D.data place).empty d

theorem SiteRecord.stored {t : KeptIndex} {rows n : ℕ} (D : SiteRecord t rows n) {place : Forest → Option ℕ}
    {label : ℕ → Forest} (law : t.Law rows) (some_label : 0 < t.size)
    (found : ∀ i < t.size, place (label i) = some i) {f : Forest} (listed : ∃ i < t.size, label i = f) :
    D.Stored place f := by
  obtain ⟨i,hi,rfl⟩ := listed
  exact ⟨i,hi,found i hi,D.present law some_label found hi⟩

end Domino.Motif.Bind.Rule

namespace Domino.Motif.Bind.Assembly
open Finset Forest Predictor Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
open Checker.Direct.Chart (RowsPaid wholeOk legal_of)
open Rule (SpotState Suffixes Dues KeptIndex SiteRecord)
noncomputable section

section Record
variable {m : Menu} {ps : List (Code × Mark)} {S lo hi : ℕ} {r : ℝ}

/-- **The finite record from eighty site records.** Premises marked TEST are finite checks on tables. Those that
stand before `D` are made once for all sites. -/
def finite80_of_records (P : LawPacket m)
    -- the premises of `finite80_of_parts` that do not speak of a site, as they stand there
    (whole : wholeOk ps = true)
    {n : ℕ} (paid : RowsPaid ps (1000000/11000001) (11000001/1000000 - joint (1000000/11000001) [] []) 0 n)
    (size : ps.length ≤ n)
    (range : ∀ i : Fin ps.length, RangeLaw (ps.get i).2.x (ps.get i).2.y)
    (root : SmallRoot Join.grid r)
    (factors : floorTest S lo hi = true)
    (s : Copy.Sheet S lo hi (sourceCodes ps)) (seed : Fin (sourceCodes ps).length)
    (empty : (ps.get (home seed)).1 = []) (pos : 0 < (markOf seed).budget)
    (listed : ∀ e ∈ s.rows, ∃ f ∈ m.labels, digits f = e.label)
    (live : ∀ i, s.rows[i].label = [1] → 0 < budgetOf s seed (some i))
    {codes : Forest → Code} (codes_eq : ∀ f ∈ m.labels, codes f = Context.code f)
    {picks : Rule.PickTable ℕ} (picked : picks.pickOk (numbered s) = true)
    {q : Params} (grid : q.g = Join.grid) {k : ℕ} (box : rootOK q k = true)
    {shelf : Shelf} (boxes : shelf.ok q = true) {T : RunTable} (paths : PathLaw shelf.read (picksOf s) T)
    (keep : ∀ p, tick (T.keep p) ≤ coefficient Join.grid r p)
    (keep_nn : ∀ f ∈ m.labels, 0 ≤ T.keep (codes f))
    -- the list of the labels: `labelAt_zero`, `labelAt_inj`, `promote_drop` and `placeBy_labelAt` give these
    {t : KeptIndex} {rows bound : ℕ} {label : ℕ → Forest} {place : Forest → Option ℕ}
    (names : Suffixes label t.drop t.size bound) (found : ∀ i < t.size, place (label i) = some i)
    (every : ∀ f ∈ m.labels, ∃ i < t.size, label i = f) (some_label : 0 < t.size)
    -- `law_of`: the shared index of the kept rows
    (law : t.Law rows)
    -- the shared columns, by places
    {rate : Bool → ℕ → ℕ → ℤ} {upper : ℕ → ℕ → ℤ} {keepAt : ℕ → ℤ}
    (rates : ∀ b, ∀ i < t.size, ∀ d ≤ 4, rate b i d = P.rates.rate b (label i) d)
    (uppers : ∀ i < t.size, ∀ d ≤ 4, upper i d = P.rates.upper (label i) d)
    -- TEST: the tree of the labels with its cuts
    {top : Rule.Plot} {part : ℕ → Rule.Plot} (up : top.inside t.size = true)
    (down : ∀ i ∈ top.cuts, (part i).inside t.size = true)
    (shape : (Rule.Plot.tree label top part).grows .nil = true)
    (cover : ∀ p ∈ m.labels, p ≠ .nil → p ∈ (Rule.Plot.tree label top part).labels)
    -- eighty sites, each with its tests of presence
    (D : Fin 80 → SiteRecord t rows ps.length)
    -- TEST: chain, slacks and floors
    (start : ∀ a, Rule.StartLaw (D a).chain (D a).kept.value) (first : ∀ a, 0 ≤ (D a).kept.value 0)
    (safe : ∀ a, ∀ f ∈ m.labels, f ≠ .nil → ∀ mode : Bool, ∀ d ∈ Finset.range 5,
      0 ≤ (((D a).data place).floors P.rates).slack mode f d)
    (kept : ∀ a, ∀ f ∈ m.labels,
      Rule.rowOk (((D a).data place).floors P.rates) ((D a).data place).kept f = true)
    (falls : ∀ a, ∀ f ∈ m.labels, Rule.fallOk (((D a).data place).floors P.rates) f = true)
    -- TEST: payments and bills
    (pay : ∀ a, ∀ i : Fin ps.length, PayLaw (D a).power (shift (ps.get i).2.x (ps.get i).2.y a)
      ((D a).point i) ((D a).expo i) ((D a).discount i))
    (bills : ∀ a, BillLaw (picksOf s) none (budgetOf s seed) (fun t ↦ (D a).discount (home (sourceOf s seed t)))
      T (D a).chain (D a).bills)
    -- the bills by places, zero where a label is not picked
    {due : Fin 80 → ℕ → ℤ} (dues : ∀ a, Dues label t.size codes picks.paid T (D a).bills keepAt (due a))
    -- TEST: the walk of the top and of each part, for each site and mode
    {entry : Fin 80 → Bool → ℕ → SpotState}
    (tops : ∀ a, ∀ mode : Bool, top.walk P.rates (((D a).data place).floors P.rates) (D a).chain
      ((D a).table rate upper keepAt (due a) bound) mode (entry a mode) (none,[]) = true)
    (parts : ∀ a, ∀ mode : Bool, ∀ i ∈ top.cuts, (part i).walk P.rates
      (((D a).data place).floors P.rates) (D a).chain ((D a).table rate upper keepAt (due a) bound) mode
      (entry a mode) (entry a mode i) = true) :
    {_F : Finite80 P
      (assignmentOf s seed root (floors_of_test root factors) (legal_of whole) empty pos listed live)
      (xAt s seed) (yAt s seed) r // ∀ a, ∀ f ∈ m.labels, (D a).Stored place f} :=
  ⟨finite80_of_parts P whole paid size range root factors s seed empty pos listed live codes_eq picked grid box
      boxes paths keep keep_nn shape cover (fun a ↦ (D a).data place) start first safe kept falls pay bills
      fun a mode ↦ Rule.Plot.walk_tree names ((D a).table_agrees names found rates uppers (dues a)) up down
        (tops a mode) (parts a mode),
    fun a f hf ↦ (D a).stored law some_label found (every f hf)⟩

end Record

end
end Domino.Motif.Bind.Assembly
