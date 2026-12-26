import Tests.Support.Upper.JoinedFormat
import Tests.Support.Upper.RowFiber
import Growth1324.Upper.Check.Contours.Close.SiteOrder
import Growth1324.Upper.Check.Rows.Tables.OneRouting

/-! Hostile inputs for the joined scan, the owner count, the site stage and the routing
transport. Each changed input must be refused, or must be shown to change nothing. -/
namespace Word22.Controls
open Packed (digits)

/-! ### Mask tests -/

/-- A missing use bit fails at each reserve that the row can enter. -/
theorem use_bit {c : Bool} {m t s : Nat} (ht : t.testBit s = true)
    (bad : m.testBit s = false) : reserveOK c m t ≠ true := by
  intro h
  have x := (reserveOK_iff.mp h s ht).1
  rw [bad] at x
  exact Bool.false_ne_true x

/-- A coarse row needs the copy bit at a fine target. -/
theorem copy_bit {m t s : Nat} (ht : t.testBit s = true) (fine : m.testBit 16 = false)
    (bad : m.testBit (8+s) = false) : reserveOK true m t ≠ true := by
  intro h
  have x := (reserveOK_iff.mp h s ht).2 rfl fine
  rw [bad] at x
  exact Bool.false_ne_true x

/-- A missing bit zero in a lane at or above the entry reserve suffices for refusal. -/
theorem lane_bit_missing {c : Bool} {g s j : Nat} (hs : s < 8) (hj : j < 8) (le : s ≤ j)
    (bad : (tagBits g j).testBit 0 = false) : lanesOK c g s ≠ true := by
  intro h
  have x := ((lanesOK_iff hs).mp h j hj le).1
  rw [bad] at x
  exact Bool.false_ne_true x

/-- Only the lanes from the entry reserve are read. A lane below it is not a demand of this
row, and the test does not invent one. -/
theorem low_lane_free :
    lanesOK true (2^176 * digits 17 8 fun j => if j = 0 then 0 else 1+2^8) 1 = true ∧
    lanesOK true (2^176 * digits 17 8 fun j => if j = 0 then 0 else 1+2^8) 0 = false ∧
    lanesOK true (2^176 * digits 17 8 fun j => if j = 7 then 1 else 1+2^8) 7 = false ∧
    lanesOK false (2^176 * digits 17 8 fun j => if j = 7 then 1 else 1+2^8) 7 = true ∧
    lanesOK true (2^176 * digits 17 8 fun j => if j = 7 then 1+2^16 else 1+2^8) 0 = true := by
  decide +kernel

/-- Starting at lane 4 accepts a missing bit at lane 3 and refuses one at lane 4. -/
theorem lane_order :
    lanesOK false (2^176 * digits 17 8 fun j => if j = 3 then 0 else 1) 4 = true ∧
    lanesOK false (2^176 * digits 17 8 fun j => if j = 4 then 0 else 1) 4 = false := by
  decide +kernel

/-- Masks above the row do not leak into the row, and the row not into the masks. -/
theorem parts_apart : tagBits (2^176-1) 0 = 0 ∧ (2^176*(2^17-1)) % 2^176 = 0 ∧
    tagBits (2^193) 0 = 0 ∧ (2^193-1) >>> 193 = 0 := by
  decide +kernel

end Word22.Controls

namespace Graph.Binding.KeyPack.JoinControls
open Forest Word22
open Tile (Run extent census census_true census_false census_succ)

variable {J : Joint} {lab : Nat → Bool} {p : Mask.Plan} {S : Store} {a b i r v : Nat}
  {ys : List Nat}

/-! ### Facts of the key check, still refused -/

theorem wrong_row (hi : i < 520198)
    (bad : J.row (blk J.store i) % 2^176 ≠ tgt J.store (window (unrank i))) :
    singleJ operands within J lab i = none := by
  cases e : singleJ operands within J lab i with
  | none => rfl
  | some v => exact absurd ((singleJ_iff hi v).mp e).1.word.2.2 bad

/-- An octet fails as a whole. No partial count leaves it. -/
theorem wrong_lane (ha : a < 520198) (hr : r < 8)
    (bad : J.row (blk J.store (a+r)) % 2^176 ≠ tgt J.store (window (unrank (a+r)))) :
    octetJ operands within J a = none := by
  cases e : octetJ operands within J a with
  | none => rfl
  | some v => exact absurd (((octetJ_iff (lab := fun _ => true) ha v).mp e).1.2 r hr).word.2.2 bad

/-! ### Mask copies -/

/-- The mask next to the source block must be the mask of the row. Changing either copy
is refused at the first key that joins them. -/
theorem wrong_copy (hi : i < 520198)
    (bad : tagBits (J.row (blk J.store i)) 0 ≠ laneTag J (unrank i)) :
    singleJ operands within J lab i = none := by
  cases e : singleJ operands within J lab i with
  | none => rfl
  | some v => exact absurd ((singleJ_iff hi v).mp e).1.copy bad

/-- A row with no use bit is refused, as in the graph row check. -/
theorem idle_row (hi : i < 520198) (bad : laneTag J (unrank i) % 2^8 = 0) :
    singleJ operands within J lab i = none := by
  cases e : singleJ operands within J lab i with
  | none => rfl
  | some v => exact absurd ((singleJ_iff hi v).mp e).1.live (by rw [bad]; exact Nat.lt_irrefl _)

/-- A coarse row that ends at a label without the coarse flag is refused. -/
theorem wrong_end (hi : i < 520198) {l : Nat} (e : window (unrank i) = .finish l)
    (tier : (laneTag J (unrank i)).testBit 16 = true) (bad : lab l = false) :
    singleJ operands within J lab i = none := by
  cases h : singleJ operands within J lab i with
  | none => rfl
  | some v =>
    have n := ((singleJ_iff hi v).mp h).1.need
    rw [tier,e] at n
    change (!true || lab l) = true at n
    rw [bad] at n
    exact absurd n Bool.false_ne_true

/-- For the 212-bit all-ones word the first block field is 4194303,
which exceeds 3145702. -/
theorem absent_row : field (2^212-1) 0 = 4194303 ∧ 3145702 < 4194303 := by
  decide +kernel

/-! ### Owners and coverage -/

/-- A row word names one owner. A second key with the same row adds nothing. -/
theorem one_owner (hab : a ≠ b) (same : blk J.store a = blk J.store b)
    (own : ownB J a = true) : ownB J b = false := by
  cases e : ownB J b with
  | false => rfl
  | true => exact absurd (owner_inj own e same) hab

/-- An unlisted row that no key uses makes the count short, so the sum test fails. -/
theorem hidden_row {N : Nat} (small : ∀ i, i < 520198 → blk J.store i < 392348)
    (up : rising 0 ys = true)
    (far : ∀ y, y ∈ ys → y < 392348 ∧ 520198 ≤ J.row y >>> 193)
    (hb : b < 392348) (free : b ∉ ys) (idle : ∀ i, i < 520198 → blk J.store i ≠ b)
    (count : census (ownB J) 0 520198 = N) : N + ys.length ≠ 392348 := by
  intro sum
  rcases cover_rows small up far (by rw [count]; exact sum) hb with h | ⟨i,hi,e⟩
  · exact free h
  · exact idle i hi e

/-- A listed row that names a real rank is refused, so a used row cannot be counted
twice. -/
theorem listed_owner {y : Nat} (bad : J.row y >>> 193 < 520198) : restOK J p y = false := by
  rw [restOK]
  have h : Nat.ble 520198 (J.row y >>> 193) = false :=
    Bool.eq_false_iff.mpr fun h => absurd (Nat.le_of_ble_eq_true h) (Nat.not_le.mpr bad)
  rw [h,Bool.false_and,Bool.and_false]

/-- Repeating a listed row is refused. -/
theorem repeated : rising 0 [5,5] = false ∧ rising 0 [6,5] = false ∧ rising 0 [5,6] = true := by
  decide

/-- Gaps, overlaps, a short end and a wrong total are refused by the piece chain. -/
theorem broken_chain :
    chainJ 0 [⟨0,[⟨1,0⟩],1⟩,⟨2,[⟨1,0⟩],1⟩] 3 2 = false ∧
    chainJ 0 [⟨0,[⟨2,0⟩],1⟩,⟨1,[⟨2,0⟩],1⟩] 3 2 = false ∧
    chainJ 0 [⟨0,[⟨1,0⟩],1⟩] 2 1 = false ∧
    chainJ 0 [⟨0,[⟨1,0⟩],1⟩] 1 2 = false ∧
    chainJ 0 [⟨0,[⟨1,0⟩],1⟩] 1 0 = false ∧
    chainJ 0 [⟨0,[⟨1,0⟩],1⟩,⟨1,[⟨0,1⟩],8⟩] 9 9 = true := by
  decide +kernel

/-- A false piece count is not a receipt. The scan has one value. -/
theorem one_count {q : List Run} {m n : Nat} (h : joinScan J lab a q = some m)
    (g : joinScan J lab a q = some n) : m = n :=
  Option.some.inj (h.symm.trans g)

/-- At zero fuel the empty range gives zero and a range of length two fails. -/
theorem fuel_out (f : Nat → Option Nat) : sumRange f 0 a 2 = none ∧ sumRange f 0 a 0 = some 0 :=
  ⟨rfl,rfl⟩

/-- One failed term fails the whole sum. -/
theorem failed_term {x : Option Nat} : plus x none = none ∧ plus none x = none := by
  cases x <;> exact ⟨rfl,rfl⟩

/-! ### The row cache inside an octet -/

/-- Eight lanes, eight rows. A cache with the scope of one octet has no hit. -/
theorem no_octet_hit (ok : check (tables S) = true) {q : Nat} (ha : a < 520198) (head : Head a)
    (hr : r < 8) (hq : q < 8) (ne : r ≠ q) : blk S (a+r) ≠ blk S (a+q) :=
  fun e => ne (lane_distinct ok ha head hr hq e)

end Graph.Binding.KeyPack.JoinControls

namespace Fused.Controls
open Contour Folded Folded.Order Signed Assembly

variable {n : ℕ} {e : Site ≃ Fin n} {B : Book} {D : Tier n} {W : Fin n → ℕ}
  {top padding : ℕ}

/-- A close word that violates one channel at a finish site fails there. -/
theorem wrong_site (h : Fused.Factors e B D W) {s : State}
    (bad : stateWith e B D top padding s = false) :
    siteWith D top padding (e (finish s)) (W (e (finish s))) = false := by
  rw [state_site,h] at bad
  exact bad

/-- States that share a finish site but not a close word cannot come from a site table.
Such a plan has no `Factors` proof and keeps the original state test. -/
theorem no_factor {s u : State} (same : finish s = finish u)
    (ne : D.pack.close s (expected B s) ≠ D.pack.close u (expected B u)) :
    ¬ ∃ W, Fused.Factors e B D W :=
  fun ⟨_,h⟩ => ne (factor_agrees h same)

/-- A word at or above the bound, or with a padding bit, is refused before any channel. -/
theorem wide_site {i : Fin n} {v : ℕ} (bad : ¬ (v < top ∧ (v &&& padding) = 0)) :
    siteWith D top padding i v = false := by
  rw [siteWith,decide_eq_false bad,Bool.false_and,Bool.false_and]

end Fused.Controls

namespace BatchZ.Controls
open Assembly Graph.Binding Graph.Binding.Mask Coefficient BlockZ

variable {z : Sharded.Input} {a : PlanZ z} (v : ReadZ.PlanR a)

/-- With stored codes, one changed code or tier still fails the original row test. The
free form omits `routeOK`, and `fixed_free` assumes `Canonical`. -/
theorem wrong_route (rows : Rows z) {i : Addr} (bad : (a.values i).coarse ≠ z.data.p.coarse i.val ∨
    (a.values i).code ≠ codeOf z.data.d i.val) : ReadZ.item a v i ≠ true := by
  intro h
  have live : z.data.p.use i.val ≠ 0 :=
    Nat.pos_iff_ne_zero.mp (block_specification (rows i)).2.1
  have b := ((rowEq a v _ i rfl live).mp h).1
  rw [loadEq] at b
  have c := before_canonical a v _ (rows i) b
  rcases bad with bad | bad
  · exact bad c.1
  · exact bad c.2

/-- A window number outside the family is refused in the free form too. -/
theorem wrong_window (K : Bool → TierK) {j : ℕ} (bad : 384 ≤ j) :
    subwindowFree v K j = false := by
  rw [subwindowFree,ite_eq_right (Nat.not_lt.mpr bad)]

end BatchZ.Controls
