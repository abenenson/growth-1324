module

public import Growth1324.Lower.Finite.Prices.Quotes.Pages.FullPages

/-! # Four rows with all their pages, for the premise `packsOk`

The rows `4*g, …, 4*g+3` make one shard, and every row has the same page lengths: `g/16` pages of 64 lanes and one
last page. A page is full when all 64 partners are at most its row. The list of a full page names every lane and is
not stored. Every other page is the last page of its row and keeps its stored list and the ordinary test.

`packs_ok` gives `packsOk` for groups `g, …, g+k-1` with `g+k ≤ 600` from two facts on single pages.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.PageCells.Groups
open Checker.Direct.Chart (Bank atNat atNat_eq)
open Shard Shard.Cut
open Full (rowTest row_eq span span_get beq_of computed_page packs_of)

/-! ## Values -/

/-- The list of a full page: a bank with one record, which names all 64 lanes. -/
def whole (i n : Nat) : Bank := .slot (Nat.add (Nat.mul 38 i) n) 18446744073709551615

/-- The cells of page `n` of row `i`. Only a page that is not full reads the stored lists `L`. -/
noncomputable def pageVal (q P L : Bank) : Value := fun c i n m ↦
  computedVal q P (bif Nat.ble (Nat.add (Nat.mul 64 n) 63) i then whole i n else L) c i n m

/-- The length of the last page of row `i`, for the whole group. -/
def size (i : Nat) : Nat := Nat.add (Nat.mul 4 (Nat.div (Nat.mod i 64) 4)) 4

def rows (g : ℕ) : List ℕ := [4*g,4*g+1,4*g+2,4*g+3]
def pages (g : ℕ) : List (ℕ × ℕ) := (List.range (g/16)).map (fun n ↦ (n,64)) ++ [(g/16,4*(g%16)+4)]

/-- The shard of group `g`. -/
noncomputable def pack (q P L : Bank) (g : ℕ) : Pack := packVal (pageVal q P L) P (rows g) (pages g)
/-- The shards of the groups `g, …, g+k-1`. -/
noncomputable def packs (q P L : Bank) (g k : ℕ) : List Pack := (List.range k).map fun t ↦ pack q P L (g+t)

/-! ## The ordinary test of a last page -/

/-- The test `guardRow` of the last page of row `i` with its stored list. A full page is left to `sweep`. -/
noncomputable def endRow (C F : Nat) (q P L : Bank) (i : Nat) : Bool :=
  atNat (Nat.div i 64) fun n ↦ Nat.ble (Nat.add (Nat.mul 64 n) 63) i || atNat (size i) fun m ↦
    own P i fun c ↦ computed q P L c i n m fun x ↦ guardRow m C F 1 c x.1 x.2

noncomputable def endOk (q P L : Bank) (i : Nat) : Bool := endRow Cut.Bank.shortC Cut.Bank.shortF q P L i

/-- The rows `lo, …, lo+m-1`, with the two bank words evaluated once. -/
noncomputable def ends (q P L : Bank) (lo m : Nat) : Bool :=
  atNat Cut.Bank.shortC fun C ↦ atNat Cut.Bank.shortF fun F ↦ span (endRow C F q P L) m lo

theorem ends_get {q P L : Bank} {lo m i : ℕ} (ok : ends q P L lo m = true) (a : lo ≤ i) (b : i < lo+m) :
    endOk q P L i = true := by
  simp only [ends,atNat_eq] at ok
  exact span_get ok a b

/-! ## One page of a group -/

theorem whole_get (i n : ℕ) : (whole i n).get (Nat.add (Nat.mul 38 i) n) = 18446744073709551615 := by
  change (bif Nat.beq (Nat.add (Nat.mul 38 i) n) (Nat.add (Nat.mul 38 i) n) then
    some 18446744073709551615 else none).getD 0 = _
  rw [Nat.beq_refl]
  rfl

/-- The test of a page does not read the other pages of its column. -/
theorem guard_pages (need C F den : ℕ) (c : Column) (ps : List Page) (p : Page) (d : Tier.Cost.Cells) :
    guardRow need C F den {c with pages := ps} p d = guardRow need C F den c p d := rfl

theorem full_page {C F : ℕ} {q P L : Bank} {i n : ℕ} (full : 64*n+63 ≤ i) (ok : rowTest q P i n = true)
    (ps : List Page) : guardRow 64 C F 1 {ownVal P i with pages := ps} (pageVal q P L (ownVal P i) i n 64).1
      (pageVal q P L (ownVal P i) i n 64).2 = true := by
  have e : Nat.ble (Nat.add (Nat.mul 64 n) 63) i = true := Nat.ble_eq.mpr full
  simp only [pageVal,e,Bool.cond_true]
  rw [← row_eq C F ps (whole_get i n)]
  exact ok

theorem last_page {q P L : Bank} {i : ℕ} (full : ¬ 64*(i/64)+63 ≤ i) (ok : endOk q P L i = true)
    (ps : List Page) : guardRow (size i) Cut.Bank.shortC Cut.Bank.shortF 1 {ownVal P i with pages := ps}
      (pageVal q P L (ownVal P i) i (i/64) (size i)).1 (pageVal q P L (ownVal P i) i (i/64) (size i)).2 = true := by
  have e : Nat.ble (Nat.add (Nat.mul 64 (i/64)) 63) i = false := by
    cases h : Nat.ble (Nat.add (Nat.mul 64 (i/64)) 63) i with
    | true => exact absurd (Nat.le_of_ble_eq_true h) full
    | false => rfl
  simp only [endOk,endRow,atNat_eq,own_eq,computed_eq] at ok
  change (Nat.ble (Nat.add (Nat.mul 64 (i/64)) 63) i || _) = true at ok
  rw [e,Bool.false_or] at ok
  simp only [pageVal,e,Bool.cond_false]
  rw [guard_pages]
  exact ok

/-! ## Shards -/

theorem rows_spec {g i : ℕ} (h : i ∈ rows g) : i/4 = g := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at h
  omega

theorem size_of {g i : ℕ} (h : i/4 = g) : size i = 4*(g%16)+4 := by
  change 4*(i%64/4)+4 = _
  omega

theorem pages_spec {g : ℕ} {x : ℕ × ℕ} (h : x ∈ pages g) :
    (x.1 < g/16 ∧ x.2 = 64) ∨ (x.1 = g/16 ∧ x.2 = 4*(g%16)+4) := by
  simp only [pages,List.mem_append,List.mem_map,List.mem_range,List.mem_singleton] at h
  rcases h with ⟨n,hn,rfl⟩|rfl
  · exact Or.inl ⟨hn,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩

/-- One group, from the packed test on its full pages and the ordinary test on its last pages. -/
theorem pack_ok {q P L : Bank} (full : ∀ i < 2400, ∀ n, 64*n+63 ≤ i → rowTest q P i n = true)
    (last : ∀ i < 2400, endOk q P L i = true) {g : ℕ} (hg : g < 600) :
    packsOk Cut.Bank.shortC Cut.Bank.shortF [pack q P L g] = true := by
  refine packs_of rfl ?_ (fun c i n m ↦ by rw [pageVal,computed_page]) ?_ ?_
  · simp only [pages,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons]
    omega
  · intro x hx
    rcases pages_spec hx with ⟨_,h⟩|⟨_,h⟩ <;> omega
  · intro i hi x hx ps
    have at_ := rows_spec hi
    have small : i < 2400 := by omega
    obtain ⟨n,m⟩ := x
    rcases pages_spec hx with ⟨h,e⟩|⟨h,e⟩
    · simp only at h e
      subst e
      exact full_page (by omega) (full i small n (by omega)) ps
    · simp only at h e
      have hn : n = i/64 := by omega
      by_cases f : 64*n+63 ≤ i
      · have m64 : m = 64 := by omega
        subst m64
        exact full_page f (full i small n f) ps
      · rw [← size_of at_] at e
        subst e hn
        exact last_page f (last i small) ps

/-- **`packsOk` for a range of groups.** -/
theorem packs_ok {q P L : Bank} (full : ∀ i < 2400, ∀ n, 64*n+63 ≤ i → rowTest q P i n = true)
    (last : ∀ i < 2400, endOk q P L i = true) {g k : ℕ} (room : g+k ≤ 600) :
    packsOk Cut.Bank.shortC Cut.Bank.shortF (packs q P L g k) = true := by
  refine List.all_eq_true.mpr fun x hx ↦ ?_
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
  have h := pack_ok full last (g := g+t) (by have := List.mem_range.mp ht; omega)
  exact List.all_eq_true.mp h _ (List.mem_singleton.mpr rfl)

end Domino.Motif.PageCells.Groups
