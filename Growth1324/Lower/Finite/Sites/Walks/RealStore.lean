module

public import Growth1324.Lower.Data.Sites.Rows.Table
public import Growth1324.Lower.Data.Sites.Chains
public import Growth1324.Lower.Finite.Sites.Walks.SiteStore

/-! # The store of the real sites

`store site` has the shared words, the kept rows and the words `site` of the labels. The words of the labels come in
fifteen parts. The floor test of a label reads no other label's word, so each part is tested on its own and
`floorP_part` carries the result to the whole. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data
open Domino.Motif.Bind.Rule.Real

noncomputable def store (site : ℕ → ℕ) : Store where
  a := a
  b := b
  z := z
  cap := capPos 0
  site := site
  kept := read kept

/-- The packed floor test of a label. -/
noncomputable def floorAt (site : ℕ → ℕ) (p : ℕ) : Bool := (store site).columns.floorP index ratePos p

theorem floorP_part {f g : ℕ → ℕ} {p : ℕ} (e : f p = g p) : floorAt f p = floorAt g p := by
  simp only [floorAt,Columns.floorP,Store.columns,store,e]
  rfl

/-! ## Walks -/

/-- The table of a store with these words of the labels. -/
noncomputable def tableOf (site : ℕ → ℕ) : NatTable := (store site).packed keep
/-- The states at the cuts. -/
noncomputable def entry (site : ℕ → ℕ) (mode : Bool) : ℕ → NatState := stateAt (tableOf site) mode up 7

/-- The packed walk of the branch below a cut. -/
noncomputable def branchAt (site : ℕ → ℕ) (mode : Bool) (c : ℕ) : Bool :=
  walkP (tableOf site) mode (entry site mode) (entry site mode c) (branch c)

theorem store_full {site : ℕ → ℕ} (h : ∀ p < 60000, siteOk (site p) = true) : (store site).Full 60000 14743 where
  a := a_fits
  b := by change b ≤ 2^54; norm_num
  z _ hd := z_fits hd
  site := h
  first := first_ok
  second := second_ok

end Domino.Motif.Bind.Rule.Lanes.Data
