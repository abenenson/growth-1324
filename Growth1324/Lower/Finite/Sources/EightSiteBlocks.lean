module

public import Growth1324.Lower.Finite.Sources.InsideAndPaid
public import Growth1324.Lower.Finite.Copies.Stored.StoredCopies
public import Growth1324.Lower.Finite.Sites.EightySiteWord

/-! # Payments of the shared list of sources, eight sites to a block

The menu is the list `marksOf M n` of the stored copies, so the coordinates are read from the word `M` of that list
for these tests. The discounts use the format of `Growth1324.Lower.Finite.Sites.EightySiteWord`, one for
each source with a lane for each site. Only the points and the exponents belong to this family. A block has one
word for the points of eight sites and one for their exponents, 64 bits a number, stored as value plus 2^63.

* Every number is a `chunk` of a stored word. A chunk of a chunk is a chunk, so a test may cut a page out once and
  read its rows from the page. The statements speak of the stored word only.
* Payment rows check presence separately. `PayLaw` alone can accept values that decode from missing fields.
* The discount in the statements is `Form.read a (low z)`, the same expression as in the bill test. The test reads
  the number `digit z a` of the lane. `Lanes` says that both agree, and `fee_present` proves it for real words. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.Bind.SourceMarks
open Checker (Mark)
open Checker.Direct (Code)
open Assembly (SiteData)
open PackedSite (Form digit)
open SiteWords (low)

/-! ## Chunks -/

/-- The `l` bits of a word from bit `s` on. -/
def chunk (z s l : ℕ) : ℕ := Nat.mod (Nat.shiftRight z s) (Nat.pow 2 l)

theorem chunk_eq (z s l : ℕ) : chunk z s l = (z >>> s) % 2^l := rfl

theorem chunk_bit (z s l t : ℕ) : (chunk z s l).testBit t = (decide (t < l) && z.testBit (s+t)) := by
  rw [chunk_eq,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]

/-- A chunk wholly inside a larger chunk can be read directly from the original word. -/
theorem chunk_chunk (z S : ℕ) {L s l : ℕ} (h : s+l ≤ L) : chunk (chunk z S L) s l = chunk z (S+s) l := by
  refine Nat.eq_of_testBit_eq fun t ↦ ?_
  rw [chunk_bit,chunk_bit,chunk_bit]
  by_cases ht : t < l
  · have u : s+t < L := by omega
    simp only [ht,u,decide_true,Bool.true_and,Nat.add_assoc]
  · simp only [ht,decide_false,Bool.false_and]

/-- Record `i` of `l` bits, read from its page of 64 records. -/
theorem chunk_row (z l i : ℕ) :
    chunk (chunk z (64*l*(i/64)) (64*l)) (l*(i%64)) l = chunk z (l*i) l := by
  have fits : l*(i%64)+l ≤ 64*l := by
    have h : l*(i%64+1) ≤ l*64 := Nat.mul_le_mul_left l (Nat.mod_lt i (by decide))
    rwa [Nat.mul_add,Nat.mul_one,Nat.mul_comm l 64] at h
  have place : 64*l*(i/64)+l*(i%64) = l*i := by
    rw [Nat.mul_comm 64 l,Nat.mul_assoc,← Nat.mul_add,Nat.div_add_mod]
  rw [chunk_chunk _ _ fits,place]

/-- Every stored word is read as the number in the lane, at each site. -/
def Lanes (W : ℕ → Option ℕ) : Prop :=
  ∀ i z, W i = some z → ∀ a : Fin 80, Form.read a (low z) = ((digit z a.val : ℕ) : ℤ)

theorem nonzero {n : ℕ} (h : Nat.ble 1 n = true) : n ≠ 0 :=
  Nat.one_le_iff_ne_zero.mp (Nat.le_of_ble_eq_true h)

/-! ## The menu of a word of marks -/

/-- A coordinate of 48 bits: the word minus 2^47. -/
def near (c : ℕ) : ℤ := Int.subNatNat c 140737488355328

theorem near_eq (c : ℕ) : near c = (c : ℤ)-2^47 := by
  rw [near,Int.subNatNat_eq_coe]
  norm_num

section Menu
variable (M n : ℕ)

theorem marks_length : (Ticks.marksOf M n).length = n := by
  rw [Ticks.marksOf,List.length_map,List.length_range]

theorem marks_get (i : Fin (Ticks.marksOf M n).length) :
    (Ticks.marksOf M n).get i = Ticks.markCell M i.val := by
  obtain ⟨i,hi⟩ := i
  have h : i < ((List.range n).map (Ticks.markCell M)).length := hi
  have e : ((List.range n).map (Ticks.markCell M))[i]'h = Ticks.markCell M i := by
    rw [List.getElem_map,List.getElem_range]
  exact e

theorem mark_x (i : ℕ) : (Ticks.markCell M i).2.x = near (chunk M (256*i+160) 48) := by
  rw [near_eq,chunk_eq]
  rfl

theorem mark_y (i : ℕ) : (Ticks.markCell M i).2.y = near (chunk M (256*i+208) 48) := by
  rw [near_eq,chunk_eq]
  rfl

/-- Key, budget and both coordinates of source `i` are stored. -/
def Held (i : ℕ) : Prop :=
  chunk M (256*i) 96 ≠ 0 ∧ chunk M (256*i+96) 64 ≠ 0 ∧ chunk M (256*i+160) 48 ≠ 0 ∧ chunk M (256*i+208) 48 ≠ 0

end Menu

/-! ## Passes over pages -/

/-- `f j` for the rows `64*p+j` of a page that lie below `n`. -/
def each (n p : ℕ) (f : ℕ → Bool) : Bool := (List.range 64).all fun j ↦ Nat.ble n (64*p+j) || f j

theorem each_get {n p : ℕ} {f : ℕ → Bool} (h : each n p f = true) {j : ℕ} (hj : j < 64) (hi : 64*p+j < n) :
    f j = true := by
  have b := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  rw [Bool.or_eq_true] at b
  exact b.resolve_left fun c ↦ absurd (Nat.le_of_ble_eq_true c) (by omega)

/-- The records `64*P` up to `64*(P+q)` of a word of marks, of those below `n`. -/
def markScan (n M P q : ℕ) (f : ℕ → ℕ → Bool) : Bool :=
  (List.range q).all fun t ↦ Matched.force (chunk M (64*256*(P+t)) (64*256)) fun m ↦
    each n (P+t) fun j ↦ f (64*(P+t)+j) (chunk m (256*j) 256)

theorem markScan_get {n M P q : ℕ} {f : ℕ → ℕ → Bool} (h : markScan n M P q f = true) {i : ℕ} (hi : i < n)
    (lo : 64*P ≤ i) (up : i < 64*(P+q)) : f i (chunk M (256*i) 256) = true := by
  have t := List.all_eq_true.mp h (i/64-P) (List.mem_range.mpr (by omega))
  rw [show P+(i/64-P) = i/64 by omega,Shard.force_eq] at t
  have s := each_get t (Nat.mod_lt i (by decide)) (by omega)
  rwa [chunk_row,Nat.div_add_mod] at s

/-- The same rows with a column of points, a column of exponents and the words of the discounts. -/
def rowScan (n : ℕ) (W : ℕ → Option ℕ) (M V E P q : ℕ) (f : ℕ → ℕ → ℕ → Option ℕ → Bool) : Bool :=
  (List.range q).all fun t ↦ Matched.force (chunk M (64*256*(P+t)) (64*256)) fun m ↦
    Matched.force (chunk V (64*64*(P+t)) (64*64)) fun v ↦ Matched.force (chunk E (64*64*(P+t)) (64*64)) fun e ↦
      each n (P+t) fun j ↦
        f (chunk m (256*j) 256) (chunk v (64*j) 64) (chunk e (64*j) 64) (W (64*(P+t)+j))

theorem rowScan_get {n : ℕ} {W : ℕ → Option ℕ} {M V E P q : ℕ} {f : ℕ → ℕ → ℕ → Option ℕ → Bool}
    (h : rowScan n W M V E P q f = true) {i : ℕ} (hi : i < n) (lo : 64*P ≤ i) (up : i < 64*(P+q)) :
    f (chunk M (256*i) 256) (chunk V (64*i) 64) (chunk E (64*i) 64) (W i) = true := by
  have t := List.all_eq_true.mp h (i/64-P) (List.mem_range.mpr (by omega))
  rw [show P+(i/64-P) = i/64 by omega,Shard.force_eq,Shard.force_eq,Shard.force_eq] at t
  have s := each_get t (Nat.mod_lt i (by decide)) (by omega)
  rwa [chunk_row,chunk_row,chunk_row,Nat.div_add_mod] at s

/-! ## Ranges -/

/-- The record is stored, and its point is inside the range of the scores. -/
def rangeCell (c : ℕ) : Bool :=
  Nat.ble 1 (chunk c 0 96) && Nat.ble 1 (chunk c 96 64) && Nat.ble 1 (chunk c 160 48) &&
    Nat.ble 1 (chunk c 208 48) && decide (RangeLaw (near (chunk c 160 48)) (near (chunk c 208 48)))

theorem rangeCell_sound {c : ℕ} (h : rangeCell c = true) :
    (chunk c 0 96 ≠ 0 ∧ chunk c 96 64 ≠ 0 ∧ chunk c 160 48 ≠ 0 ∧ chunk c 208 48 ≠ 0) ∧
      RangeLaw (near (chunk c 160 48)) (near (chunk c 208 48)) := by
  rw [rangeCell,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨k,b⟩,x⟩,y⟩,r⟩ := h
  exact ⟨⟨nonzero k,nonzero b,nonzero x,nonzero y⟩,of_decide_eq_true r⟩

/-- Every source of the menu is stored and inside the range. -/
theorem range_sound {n M q : ℕ} (h : markScan n M 0 q (fun _ c ↦ rangeCell c) = true) (size : n ≤ 64*q)
    (i : Fin (Ticks.marksOf M n).length) : Held M i.val ∧
      RangeLaw ((Ticks.marksOf M n).get i).2.x ((Ticks.marksOf M n).get i).2.y := by
  have hi : i.val < n := i.2.trans_eq (marks_length M n)
  have t := rangeCell_sound (markScan_get h hi (by omega) (by omega))
  rw [chunk_chunk _ _ (show 0+96 ≤ 256 by decide),chunk_chunk _ _ (show 96+64 ≤ 256 by decide),
    chunk_chunk _ _ (show 160+48 ≤ 256 by decide),chunk_chunk _ _ (show 208+48 ≤ 256 by decide),
    ← mark_x,← mark_y,← marks_get M n i] at t
  exact t

/-! ## Payments -/

/-- All five numbers of a row are stored, and they pay at site `a`. -/
def payCell (k : ℕ) (a : Fin 80) (c v e : ℕ) : Option ℕ → Bool
  | some z => Nat.ble 1 (chunk c 160 48) && Nat.ble 1 (chunk c 208 48) && Nat.ble 1 v && Nat.ble 1 e &&
      Matched.force (digit z a.val) fun w ↦ Nat.ble 1 w &&
        payTest k (shift (near (chunk c 160 48)) (near (chunk c 208 48)) a) (value v) (value e) (Int.ofNat w)
  | none => false

theorem payCell_sound {k : ℕ} {a : Fin 80} {c v e : ℕ} {o : Option ℕ} (h : payCell k a c v e o = true) :
    ∃ z, o = some z ∧ (v ≠ 0 ∧ e ≠ 0 ∧ digit z a.val ≠ 0) ∧
      PayLaw k (shift (near (chunk c 160 48)) (near (chunk c 208 48)) a) (value v) (value e)
        ((digit z a.val : ℕ) : ℤ) := by
  cases o with
  | none => exact absurd h Bool.false_ne_true
  | some z =>
    rw [payCell,Shard.force_eq,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
      Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨_,_⟩,hv⟩,he⟩,hw,t⟩ := h
    exact ⟨z,rfl,⟨nonzero hv,nonzero he,nonzero hw⟩,payTest_iff.mp t⟩

/-- Entry `i` of a column of 64-bit words, each stored as value plus 2^63. -/
def entry (V i : ℕ) : ℤ := value (chunk V (64*i) 64)

/-- The point, the exponent and the discount of source `i` are stored for site `a`, and they pay. -/
def Settled (ps : List (Code × Mark)) (k : ℕ) (a : Fin 80) (W : ℕ → Option ℕ) (V E : ℕ)
    (i : Fin ps.length) : Prop :=
  ∃ z, W i.val = some z ∧
    (chunk V (64*i.val) 64 ≠ 0 ∧ chunk E (64*i.val) 64 ≠ 0 ∧ Form.read a (low z) ≠ 0) ∧
    PayLaw k (shift (ps.get i).2.x (ps.get i).2.y a) (entry V i.val) (entry E i.val) (Form.read a (low z))

theorem rows_sound {k n : ℕ} {a : Fin 80} {W : ℕ → Option ℕ} {M V E P q : ℕ}
    (law : Lanes W) (h : rowScan n W M V E P q (payCell k a) = true) (i : Fin (Ticks.marksOf M n).length)
    (lo : 64*P ≤ i.val) (up : i.val < 64*(P+q)) : Settled (Ticks.marksOf M n) k a W V E i := by
  have hi : i.val < n := i.2.trans_eq (marks_length M n)
  obtain ⟨z,hz,⟨hv,he,hw⟩,p⟩ := payCell_sound (rowScan_get h hi lo up)
  have same := law i.val z hz a
  rw [chunk_chunk _ _ (show 160+48 ≤ 256 by decide),chunk_chunk _ _ (show 208+48 ≤ 256 by decide),
    ← mark_x,← mark_y,← marks_get M n i,← same] at p
  exact ⟨z,hz,⟨hv,he,by rw [same]; exact Int.natCast_ne_zero.mpr hw⟩,p⟩

/-! ## Blocks of eight sites -/

/-- Block `b` has the sites `4b` to `4b+3` and `76-4b` to `79-4b`. So block 0 has both ends, sites 1 and 79
among them, and block 9 has the middle. -/
def siteAt (b : Fin 10) (s : Fin 8) : Fin 80 :=
  ⟨bif Nat.blt s.val 4 then 4*b.val+s.val else 72-4*b.val+s.val,by
    have hb := b.2
    have hs := s.2
    cases Nat.blt s.val 4 with
    | true => rw [Bool.cond_true]; omega
    | false => rw [Bool.cond_false]; omega⟩

/-- Column `s` of a word of columns with `n` numbers each. -/
def columnOf (n B s : ℕ) : ℕ := chunk B (64*n*s) (64*n)

/-- The rows `64*P` up to `64*(P+q)` at one site of a block. Its two columns are cut out once. -/
def blockScan (k n : ℕ) (b : Fin 10) (s : Fin 8) (W : ℕ → Option ℕ) (M B C P q : ℕ) : Bool :=
  Matched.force (columnOf n B s.val) fun V ↦ Matched.force (columnOf n C s.val) fun E ↦
    rowScan n W M V E P q (payCell k (siteAt b s))

/-- **Two passes settle all sources at one site of a block.** -/
theorem settle {k n q r : ℕ} {b : Fin 10} {s : Fin 8} {W : ℕ → Option ℕ} {M B C : ℕ}
    (law : Lanes W) (first : blockScan k n b s W M B C 0 q = true)
    (second : blockScan k n b s W M B C q r = true) (size : n ≤ 64*(q+r)) (i : Fin (Ticks.marksOf M n).length) :
    Settled (Ticks.marksOf M n) k (siteAt b s) W (columnOf n B s.val) (columnOf n C s.val) i := by
  have hi : i.val < n := i.2.trans_eq (marks_length M n)
  rw [blockScan,Shard.force_eq,Shard.force_eq] at first second
  rcases Nat.lt_or_ge i.val (64*q) with h|h
  · exact rows_sound law first i (by omega) (by omega)
  · exact rows_sound law second i h (by omega)

/-! ## The site data that read these tables -/

/-- The site takes power, points and exponents from these columns. Its discount is what the shared words hold,
wherever they hold one. The last field is the condition of `Assembly.Holds`, so one site serves both tests. -/
structure Draws {n : ℕ} (D : SiteData n) (k : ℕ) (a : Fin 80) (W : ℕ → Option ℕ) (V E : ℕ) : Prop where
  power : D.power = k
  point : ∀ i, D.point i = entry V i.val
  expo : ∀ i, D.expo i = entry E i.val
  discount : ∀ i v, (W i.val).map (fun z ↦ Form.read a (low z)) = some v → D.discount i = v

/-- Such a site exists, whatever the other fields are. -/
def drawn {n : ℕ} (D : SiteData n) (k : ℕ) (a : Fin 80) (W : ℕ → Option ℕ) (V E : ℕ) : SiteData n :=
  { D with power := k, point := fun i ↦ entry V i.val, expo := fun i ↦ entry E i.val,
           discount := fun i ↦ ((W i.val).map fun z ↦ Form.read a (low z)).getD 0 }

theorem drawn_draws {n : ℕ} (D : SiteData n) (k : ℕ) (a : Fin 80) (W : ℕ → Option ℕ) (V E : ℕ) :
    Draws (drawn D k a W V E) k a W V E where
  power := rfl
  point _ := rfl
  expo _ := rfl
  discount i v h := by
    change ((W i.val).map fun z ↦ Form.read a (low z)).getD 0 = v
    rw [h,Option.getD_some]

/-- The premise `pay` of `finite80_of_parts` at one source and one site. -/
theorem Draws.pays {ps : List (Code × Mark)} {D : SiteData ps.length} {k : ℕ} {a : Fin 80}
    {W : ℕ → Option ℕ} {V E : ℕ} (d : Draws D k a W V E) {i : Fin ps.length} (h : Settled ps k a W V E i) :
    PayLaw D.power (shift (ps.get i).2.x (ps.get i).2.y a) (D.point i) (D.expo i) (D.discount i) := by
  obtain ⟨z,hz,_,p⟩ := h
  rw [d.power,d.point,d.expo,d.discount i (Form.read a (low z)) (by rw [hz,Option.map_some])]
  exact p

end Domino.Motif.Bind.SourceMarks
