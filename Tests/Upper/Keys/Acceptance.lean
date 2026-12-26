import Growth1324.Upper.Check.Keys.KeyAcceptance
import Tests.Support.Upper.TableWords
import Tests.Upper.Keys.Partition
import Tests.Support.Shared.Refuses

/-! Hostile inputs for the packed scans and the integrated Boolean. Each one must be
rejected. The controls for cuts, tiles and transport are in `Tests.Upper.Keys.Partition`. -/
namespace Graph.Binding.KeyPack.Controls
open Graph.Forest Word22
open Packed (digits)

variable {S : Store} {a i b c : Nat}

/-! ### The key check -/

theorem wrong_row (hi : i < 520198) (bad : S.row (blk S i) ≠ tgt S (window (unrank i))) :
    single operands within S i ≠ true :=
  fun h => bad ((single_iff hi).mp h).2.2

/-- The octet scan sees the error at each reserve. -/
theorem wrong_lane {r : Nat} (ha : a < 520198) (hr : r < 8)
    (bad : S.row (blk S (a+r)) ≠ tgt S (window (unrank (a+r)))) :
    octet operands within S a ≠ true :=
  fun h => bad (((octet_iff ha).mp h).2 r hr).2.2

/-- The missing-block value 392348 and everything above it fail. -/
theorem missing_block {r : Nat} (ha : a < 520198) (hr : r < 8)
    (bad : 392348 ≤ blk S (a+r)) : octet operands within S a ≠ true :=
  fun h => absurd (((octet_iff ha).mp h).2 r hr).1 (by omega)

theorem bad_target (hi : i < 520198) (bad : 392348 ≤ blk S i) : check (tables S) ≠ true :=
  fun h => absurd (check_words.mp h i hi).1 (by omega)

/-- A cut that starts an octet at reserve one or later is refused. -/
theorem misaligned (ha : a < 520198) {l s : Nat} {x y : Forest} {st : Stack}
    (e : unrank a = ⟨l,x,(y,s+1)::st⟩) : octet operands within S a ≠ true := by
  intro h
  obtain ⟨⟨_,_,_,_,e'⟩,_⟩ := (octet_iff ha).mp h
  rw [e] at e'
  simp at e'

/-- An empty stack is not an octet. -/
theorem no_frame (ha : a < 520198) {l : Nat} {x : Forest} (e : unrank a = ⟨l,x,[]⟩) :
    octet operands within S a ≠ true := by
  intro h
  obtain ⟨⟨_,_,_,_,e'⟩,_⟩ := (octet_iff ha).mp h
  rw [e] at e'
  simp at e'

/-- Bits above field seven are an error, not padding. -/
theorem stray_bits (hi : i < 520198) (bad : 2^176 ≤ S.row (blk S i)) :
    check (tables S) ≠ true := by
  intro h
  obtain ⟨hk,eq⟩ := rank_unrank hi
  obtain ⟨_,row,hr,_⟩ := global_sound h _ hk
  rw [eq] at hr
  change rowList (S.row (blk S i)) = some row at hr
  rw [rowList,ite_eq_right (Nat.not_lt.mpr bad)] at hr
  exact Option.some_ne_none _ hr.symm

theorem long_label (hi : i < 520198) {l : Nat} (e : window (unrank i) = .finish l)
    (bad : 6918 < l) : single operands within S i ≠ true := by
  intro h
  have w := ((single_iff hi).mp h).2.1
  rw [e] at w
  exact absurd w (Nat.not_le.mpr bad)

/-- The top reserve saturates. A cyclic shift is a different word. -/
theorem saturates :
    slide 1 (digits 22 8 fun r => r) = digits 22 8 (fun r => min 7 (r+1)) ∧
    slide 7 (digits 22 8 fun r => r) = 7 * ones ∧
    slide 1 (digits 22 8 fun r => r) ≠ digits 22 8 (fun r => (r+1) % 8) := by
  decide +kernel

/-- Exchanging two different fields changes the word. -/
theorem swapped {f g : Nat → Nat} (hf : ∀ i, i < 8 → f i < 2^22)
    (hg : ∀ i, i < 8 → g i < 2^22) {j : Nat} (hj : j < 8) (ne : f j ≠ g j) :
    digits 22 8 f ≠ digits 22 8 g :=
  fun h => ne ((digits_inj hf hg).mp h j hj)

/-- The stride cannot be dropped when the nested reserve changes. -/
theorem stale_stride (l : Nat) (u v q y : Forest) (st : Stack) {r : Nat} (hr : 0 < r) :
    rank ⟨l,.n u v,(q,0)::(y,r)::st⟩ ≠ rank ⟨l,.n u v,(q,0)::(y,0)::st⟩ := by
  rw [stride]
  have pos : 0 < catalan (vertices (.n u v)) := by
    have := (forest_encode (.n u v)).1
    omega
  have := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 8) pos) hr
  omega

/-- Shards join only when they meet. -/
theorem typed_join (h : Span S a b) (g : Span S b c) (_gap : Span S (b+1) c)
    (_other : Span S (a+1) b) : Span S a c := by
  refuses exact h.join _gap
  refuses exact _other.join g
  exact h.join g

/-- The old key test bounds the target block of every `.go` result at a checked key.
For a reserve `r` leading to `t`, the block at `rank t` must be below 392348. -/
theorem old_bounds_targets (h : keyOK (tables S) i = true) (hi : i < 520198) {t : Key}
    {s : Nat} (r : Fin 8) (e : stop (unrank i) r.val = .go t s) :
    blk S (rank t) < 392348 := by
  obtain ⟨hk,eq⟩ := rank_unrank hi
  have law := keyOK_sound hk ((congrArg (keyOK (tables S)) eq).trans h)
  obtain ⟨_,_,_,_,ok⟩ := law
  have back := (ok r).2.1
  rw [e] at back
  exact back.2.1.2.2

/-! ### Rank numerals -/

/-- The old eighteen-bit field width is impossible, for any numeral. -/
theorem no_narrow : ¬ ∀ i, i < 220 → wideF i < 2^18 := narrow_false

/-- Twenty bits hold the field that eighteen bits lose. -/
theorem wide_fits : wideF 216 < 2^20 ∧ ¬ wideF 216 < 2^18 := by
  rw [wide_big]
  decide

theorem wrong_cat {w : Grid} (bad : w.cat ≠ digits 16 11 catalan) : ¬ w.OK :=
  fun h => bad h.cat

theorem wrong_lay {w : Grid} (bad : w.lay ≠ digits 20 24 layF) : ¬ w.OK :=
  fun h => bad h.lay

theorem wrong_catalan : catWord + 1 ≠ digits 16 11 catalan := by
  rw [← catWord_ok]
  exact Nat.succ_ne_self _

/-- One changed digit in a real numeral fails its guard. -/
theorem wrong_digit : ¬ Grid.OK { grid with wide := wideWord + 1 } := by
  intro h
  have e : wideWord + 1 = digits 20 220 wideF := h.wide
  rw [← wideWord_ok] at e
  exact Nat.succ_ne_self _ e

/-! ### The integrated scan and its literal pieces -/

/-- A bad last rank is seen for every list of cuts. It is bare and lies after the last
octet, so an octet-only scan would skip this single-key check. -/
theorem last_key (cs : List Nat) (bad : 392348 ≤ S.one 520197) : gridKeys S cs ≠ true := by
  intro h
  have lt := (check_words.mp ((gridKeys_iff S cs).mp h) 520197 (by decide)).1
  rw [Tile.Controls.blk_bare Tile.Controls.last_bare] at lt
  omega

theorem chain_end {ps : List (Nat × List Tile.Run)} {a b c : Nat}
    (h : chained a ps b = true) (g : chained a ps c = true) : b = c := by
  induction ps generalizing a with
  | nil => exact (Nat.eq_of_beq_eq_true h).symm.trans (Nat.eq_of_beq_eq_true g)
  | cons x xs ih =>
    rw [chained,Bool.and_eq_true] at h g
    exact ih h.2 g.2

/-- Pieces that stop after the last octet, at rank 512476, do not reach the end. -/
theorem no_tail {ps : List (Nat × List Tile.Run)} (h : chained 0 ps 512476 = true) :
    chained 0 ps 520198 ≠ true :=
  fun g => absurd (chain_end h g) (by decide)

/-- A gap or an overlap between two pieces is refused. -/
theorem no_gap {p q : List Tile.Run} {ps : List (Nat × List Tile.Run)}
    (bad : c ≠ a + Tile.extent p) : chained a ((a,p)::(c,q)::ps) b ≠ true := by
  intro h
  simp only [chained,Bool.and_eq_true] at h
  exact bad (Nat.eq_of_beq_eq_true h.2.1)

/-- The empty chain does not certify the key check. -/
theorem empty_chain : chained 0 [] 520198 ≠ true := by
  decide

end Graph.Binding.KeyPack.Controls

namespace GlobalCheck.SlimControls
open Graph.Binding Graph.Binding.KeyPack Folded.Order

variable {s : Packet} {S : Store} {f : Skel} {cs : List ℕ}

/-- If the tables agree and the tree is filled from `f`, rejection by `accept` implies rejection by `slim`. -/
theorem reject (hd : Agree s.d (tables S)) (ht : s.tree = fillTree (book s) f)
    (bad : accept s ≠ true) : slim s S f cs ≠ true :=
  fun h => bad (slim_sound hd ht h)

/-- One missing row at a checked address fails the graph row check, whatever the key check says. -/
theorem missing_row {j : ℕ} (hj : j < 392348) (bad : 2^176 ≤ S.row j) :
    slim s S f cs ≠ true := by
  intro h
  simp only [slim,Bool.and_eq_true] at h
  have ok := Mask.blocks_iff.mp h.2.1.2 j hj
  rw [packed_eq] at ok
  obtain ⟨_,_,_,_,row,hr,_⟩ := Mask.block_specification ok
  change rowList (S.row j) = some row at hr
  rw [rowList,ite_eq_right (Nat.not_lt.mpr bad)] at hr
  contradiction

/-- A bad key fails `slim` for every list of cuts. -/
theorem bad_key {i : ℕ} (hi : i < 520198) (bad : 392348 ≤ blk S i) :
    slim s S f cs ≠ true := by
  intro h
  simp only [slim,Bool.and_eq_true] at h
  exact KeyPack.Controls.bad_target hi bad ((gridKeys_iff S cs).mp h.2.1.1.1)

end GlobalCheck.SlimControls

namespace Assembly.RouteControls
open Graph.Binding Graph.Binding.Mask

variable {d : Tables} {p : Graph.Binding.Mask.Plan} {strict : Bool} {c : ℕ}

/-- The row test: one changed code fails even though the row itself is accepted. -/
theorem changed_code (ok : blockOK d p strict c = true) {t : Bool} {z : Fin 8 → ℤ}
    {j : Fin 8} (bad : z j ≠ codeOf d c j) : routeOK d p c t z ≠ true :=
  fun h => bad (congrFun ((route_iff ok).mp h).2 j)

theorem changed_tier (ok : blockOK d p strict c = true) {t : Bool} {z : Fin 8 → ℤ}
    (bad : t ≠ p.coarse c) : routeOK d p c t z ≠ true :=
  fun h => bad ((route_iff ok).mp h).1

/-- The graph row check is needed. The default code zero on a missing row is refused. -/
theorem needs_row (none' : d.rows c = none) :
    routeOK d p c (p.coarse c) (codeOf d c) ≠ true := route_missing none' _ _

end Assembly.RouteControls

namespace ContourBinding.SlimControls
open Contour Folded.Order

variable {B : Book} {q₀ : ℕ} {s : State} {x p : Literal}

/-- The contour check: positivity stays in the row. -/
theorem zero_gauge (bad : x.g = 0) : slimRow q₀ s x p ≠ true := by
  intro h
  rw [slimRow,decide_eq_true_eq] at h
  exact Nat.ne_of_gt h.1 bad

theorem zero_price (bad : x.hs = 0) : slimRow q₀ s x p ≠ true := by
  intro h
  rw [slimRow,decide_eq_true_eq] at h
  exact Nat.ne_of_gt h.2.1 bad

/-- A wrong parent or a repeated root is rejected by the state tree. -/
theorem wrong_parent {r : State} {c t : Skel} (bad : advance s ≠ r) :
    skelOK r (.cons s c t) ≠ true := by
  intro h
  simp only [skelOK,Bool.and_eq_true,decide_eq_true_eq] at h
  exact bad h.1.1.1

theorem repeated_root {r : State} {c t : Skel} : skelOK r (.cons ao c t) ≠ true := by
  intro h
  simp only [skelOK,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1.2 rfl

/-- The key test is a theorem only for constructed prices. A free table can fail it. -/
theorem free_prices (bad : B.H (suffix s.val) ≠ B.H (current s.val)) :
    rowOK B s x p ≠ true := by
  intro h
  rw [rowOK,decide_eq_true_eq] at h
  have k := h.1
  rw [keysOK,decide_eq_true_eq] at k
  exact bad k.2

end ContourBinding.SlimControls

namespace Fused.CloseControls
open Contour Folded.Order Word22

variable {n : ℕ} {P : Plan} {e : Site ≃ Fin n} {B : Book} {sel : ℕ → Bool}
  {F : ℕ → Signed.Reserve n → ℤ} {s : State} {v : ℕ}

/-- The tests of the packed and extra columns: one wrong selected digit fails the word test. -/
theorem wrong_digit (hv : v < 2^((30+P.a)*(P.w*7))) {j : ℕ} (hj : j < P.w*7)
    (hs : sel (j % P.w) = true) (bad : digit P v j ≠ closeAt P e F s j) :
    ¬ (rangeOK P e sel F s = true ∧ (v &&& laneMask P sel) = siteWord P e sel F s) :=
  fun h =>
    have B : Book := ⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ => none,fun _ => []⟩
    bad ((lanes_iff P e B sel F s).mp ((close_word P e B sel F s hv).mpr h) j hj hs)

/-- With every lane unselected, any two words agree after masking. -/
theorem unselected (h : ∀ l, sel l = false) (v w : ℕ) :
    (v &&& laneMask P sel) = (w &&& laneMask P sel) := by
  have z : laneMask P sel = Packed.digits (30+P.a) (P.w*7) (fun _ => 0) :=
    digits_congr fun j _ => by simp [h]
  rw [z,digits_const,Nat.zero_mul,Nat.and_zero,Nat.and_zero]

end Fused.CloseControls
