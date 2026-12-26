import Growth1324.Upper.Check.Payments.Ranges.SiteSpans

/-! Presence of the records of a bank, and the three jobs of a tier from the rules of its sites.

`here` and `bankHere` are the definitions of the target packet, word for word. A walk over the tree
that never opens a leaf proves them. -/
namespace PriceSlots
open Word22 CloseRule PriceRange
open TableCodec (Bank)
open PayTab (Tab)

def here {α : Type} : Tab α → ℕ → ℕ → Bool
  | .leaf _, 0, i => i == 0
  | .node l r, h+1, i => if i < 2^h then here l h i else here r h (i-2^h)
  | _, _, _ => false

def bankHere (b : TableCodec.Bank) (n : ℕ) : Bool :=
  decide (b.total = n ∧ 0 < b.per) &&
    (List.range ((n-1) / b.per + 1)).all fun p => here b.parts b.depth p

/-- The first `n` places of the tree hold a leaf. -/
def full {α : Type} : Tab α → ℕ → ℕ → Bool
  | .leaf _, 0, n => decide (n ≤ 1)
  | .node l r, h+1, n => if n ≤ 2^h then full l h n else full l h (2^h) && full r h (n-2^h)
  | _, _, _ => false

theorem full_here {α : Type} (t : Tab α) (h n : ℕ) (ok : full t h n = true) {i : ℕ} (hi : i < n) :
    here t h i = true := by
  induction t generalizing h n i with
  | leaf a =>
    cases h with
    | zero =>
      have := of_decide_eq_true ok
      obtain rfl : i = 0 := by omega
      rfl
    | succ h => exact absurd ok Bool.false_ne_true
  | node l r hl hr =>
    cases h with
    | zero => exact absurd ok Bool.false_ne_true
    | succ h =>
      rw [full] at ok
      rw [here]
      split_ifs at ok with le
      · rw [ite_eq_left (by omega)]
        exact hl h n ok hi
      · rw [Bool.and_eq_true] at ok
        split_ifs with lt
        · exact hl h _ ok.1 lt
        · exact hr h _ ok.2 (by omega)

/-- **Presence of a bank** from its sizes and one walk over its tree. -/
theorem bank_here {b : Bank} {n c : ℕ} (total : b.total = n) (per : 0 < b.per)
    (count : (n-1) / b.per + 1 = c) (ok : full b.parts b.depth c = true) :
    bankHere b n = true := by
  subst count
  rw [bankHere,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  exact ⟨⟨total,per⟩,fun p hp => full_here _ _ _ ok (List.mem_range.mp hp)⟩

/-- **All three jobs of a tier**: the sources, the slots and the rows. -/
theorem tier_full {p : Gauge.Packet} {t : Bool} {M d c F : Bank}
    (f : Form p t Tables.phi M d c F) (v : PayTab.TreeCache (Gauge.input p)) (o : Outputs F)
    (w : Widths Tables.phi M c) (wd : Widths Tables.phi d c)
    (cells : Cells p v t Tables.phi M d F) (rows : RowCells p v t Tables.phi c F)
    (hm : 0 < (p.sheets t).m) (small : 2*(p.sheets t).m < 2^10)
    (all : ∀ i, i < 16796 → SiteRule Tables.phi d c F (p.sheets t).k (p.sheets t).m i)
    (j : _) : PayBranch.Full (Gauge.bundle p) v t j := by
  cases j with
  | sources => exact sources_full f v w wd o
  | points family => exact points_full f v o cells rows hm small all family

/-- The form of the target field, for one tier: each range below the count runs to `true`. -/
theorem ranges_of {p : Gauge.Packet} {v : PayTab.TreeCache (Gauge.input p)} {t : Bool}
    (h : ∀ j, PayBranch.Full (Gauge.bundle p) v t j) (j : _) (k : ℕ)
    (hk : k < BoundaryParts.count (RowSource.extent (Gauge.bundle p) t j)) :
    PayBranch.run (Gauge.bundle p) v t j k = true :=
  h j ⟨k,hk⟩

end PriceSlots
