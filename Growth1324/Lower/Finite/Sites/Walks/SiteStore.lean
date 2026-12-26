module

public import Growth1324.Lower.Finite.Sites.Packing.WordBanks
public import Growth1324.Lower.Finite.Walks.TreeByPlaces

/-! # Eighty real sites from one set of tests

What a store must pass is listed in `Store.Full`: its words are there and within bounds. `floors_all` turns the packed
floor tests into the floor tests of each site, and `walks_all` turns one packed walk of the trunk and one packed walk of
each branch into the walks of each site, over the real tree with the shared rates.

The tree is cut at the 429 labels with seven vertices. The state at a cut is computed here by going down from the empty
label (`stateAt`), with the parents in one word. Nothing about that computation is trusted: the walk of the trunk
compares each state with the one that arrives there. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes
open Domino.Motif.Bind.Rule.Real

/-! ## The tests of a store -/

namespace Store
variable (V : Store)

/-- What eighty sites hold in common: `keep`, by places. -/
noncomputable abbrev packed (keep : ℕ → ℕ) : NatTable := V.columns.table index ratePos upperPos keep 18

variable {V} {n : ℕ} {D : ℕ → SiteRecord index 14743 n}

/-- **The floor tests of all sites.** -/
theorem floors_all (R : V.columns.Reads index D)
    (tests : ∀ p, 0 < p → p < 60000 → V.columns.floorP index ratePos p = true) :
    ∀ i < 80, ∀ p, 0 < p → p < 60000 → (D i).floorOk ratePos p = true := fun i hi p pos hp ↦
  (Columns.floorP_sound R index_law pos hp (tests p pos hp)).1 i hi

/-- **The walks of all sites**, from one packed walk of the trunk and one of each branch. -/
theorem walks_all (F : V.Full 60000 14743) (R : V.columns.Reads index D) (cap : V.cap = capPos 0) {keep : ℕ → ℕ}
    (hk : ∀ p < 60000, keep p ≤ 2^55)
    (tests : ∀ p, 0 < p → p < 60000 → V.columns.floorP index ratePos p = true) {cut : ℕ → Bool} {mode : Bool}
    {entry : ℕ → NatState} (first : walkP (V.packed keep) mode entry (none,[]) (trunk cut 18 0) = true)
    (rest : ∀ c < 60000, cut c = true → walkP (V.packed keep) mode entry (entry c) (branch c) = true) :
    ∀ i < 80, (trunk cut 18 0).walkN ((D i).natTable ratePos upperPos keep (fun p ↦ lane 192 (V.columns.own p) i)
        (capPos 0) 18) mode (fun c ↦ Lanes.site i (entry c)) (none,[]) = true ∧
      ∀ c ∈ (trunk cut 18 0).cuts, (branch c).walkN ((D i).natTable ratePos upperPos keep
        (fun p ↦ lane 192 (V.columns.own p) i) (capPos 0) 18) mode (fun c ↦ Lanes.site i (entry c)) (Lanes.site i (entry c)) = true := by
  have A := Columns.table_agrees (upper := upperPos) (m := 18) R index_law (by norm_num) hk (fun p hp ↦ (F.own hp).1)
    (by norm_num) tests
  rw [show V.columns.cap = capPos 0 from cap] at A
  exact walkP_parts A (trunk_inside cut 18 (by norm_num))
    (fun c hc ↦ trunk_inside _ 18 (trunk_cuts (by norm_num) hc).1) first
    fun c hc ↦ rest c (trunk_cuts (by norm_num) hc).1 (trunk_cuts (by norm_num) hc).2

end Store

/-! ## The states at the cuts -/

/-- The labels with seven vertices. -/
def cutAt (i : ℕ) : Bool := Nat.ble 197 i && Nat.blt i 626

/-- The state after one more vertex. -/
def growS (T : NatTable) (mode : Bool) (x : NatState) (top : Bool) (k : ℕ) : NatState :=
  match Spot.next mode x.1 top k with
  | .initial d => Matched.force d fun d ↦ Matched.force (capAtN T (.initial d)) fun u ↦
      Matched.force (heightP T.a T.b u (storedP T (.initial d)) (T.charge k) x.2) fun y ↦ (some (.initial d),(u,y)::x.2)
  | .seen b i d => Matched.force i fun i ↦ Matched.force d fun d ↦ Matched.force (capAtN T (.seen b i d)) fun u ↦
      Matched.force (heightP T.a T.b u (storedP T (.seen b i d)) (T.charge k) x.2) fun y ↦ (some (.seen b i d),(u,y)::x.2)

/-- The state of the label at place `p`, if it has at most `n` vertices. `up` gives the parents. -/
noncomputable def stateAt (T : NatTable) (mode : Bool) (up : ℕ → ℕ) : ℕ → ℕ → NatState
  | 0, _ => (none,[])
  | n+1, p => bif Nat.beq p 0 then (none,[]) else Matched.force (up p) fun q ↦ Matched.force (gapPlace p) fun k ↦
      growS T mode (stateAt T mode up n q) (Nat.beq (pointer 1 p) 0) k

/-- Ranges of cuts, joined. -/
theorem cuts_of {p : ℕ → Bool} (h : rangeOk p 429 197 = true) : ∀ c < 60000, cutAt c = true → p c = true := by
  intro c _ e
  rw [cutAt,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at e
  exact rangeOk_at h e.1 e.2

end Domino.Motif.Bind.Rule.Lanes
