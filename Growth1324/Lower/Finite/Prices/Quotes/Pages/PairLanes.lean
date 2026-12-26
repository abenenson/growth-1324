module

public import Growth1324.Lower.Finite.Prices.Quotes.Pages.FourRows
public import Growth1324.Lower.Finite.Pages.Quotes.QuoteCover

/-! # `linesOk` for the real pages, without a run over the pairs

`linesOk` compares every pair of rows with one stored lane: the two budgets, the score and the credit under the
quote. The cells are computed from the partner table and the quotes, so these comparisons hold for all banks at once
and nothing is evaluated here. Two premises remain about the menu: its marks are the partner table (`marks`), and
its quote is at least the one that the page reads. `quote_of` gives the second for a quote table whose words fit in 2,560 bits.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.PageCells.Lines
open Checker (Mark dot)
open Checker.Direct.Chart (Bank atNat atNat_eq)
open Shard Shard.Cut Shard.Cut.Cover
open Full (slice_eq slice_lt slice_slice field_eq field_zero cut_pack spread_pack computed_page own_raw quote_lt)
open Groups (pageVal pack packs pages rows whole)

/-! ## Marks and positions -/

/-- Budget and coordinates of row `i` in the partner table. -/
noncomputable def markAt (P : Bank) (i : ℕ) : Mark :=
  ⟨slice (P.get (i/64)) (64*(i%64)) 64,signed (slice (P.get (i/64)) (4096+64*(i%64)) 64),
    signed (slice (P.get (i/64)) (8192+64*(i%64)) 64)⟩
noncomputable def marks (P : Bank) : List Mark := (List.range 2400).map (markAt P)

/-- Row `i` is column `i%4` of shard `i/4-g`, and partner `j` is lane `j%64` of page `j/64`. -/
def lineAt (g i : ℕ) : Line := ⟨i/4-g,i%4,(List.range (i+1)).map fun j ↦ ⟨j/64,j%64⟩⟩
def lines (g k : ℕ) : List Line := (List.range (4*k)).map fun t ↦ lineAt g (4*g+t)

/-! ## The two walks of `linesOk` -/

theorem spots_of {a : Mark} {f : ℕ → ℕ} {d : ℕ} {c : Column} {bs : List Mark} : ∀ {qs : List Spot} {j : ℕ},
    qs.length = bs.length → (∀ k b s, bs[k]? = some b → qs[k]? = some s → spotOk a b (f (j+k)) d c s = true) →
      spotsOk a f d c j bs qs = true := by
  induction bs with
  | nil =>
    intro qs j len _
    rw [List.length_nil] at len
    rw [List.length_eq_zero_iff.mp len]
    rfl
  | cons b bs ih =>
    intro qs j len h
    cases qs with
    | nil => cases len
    | cons s qs =>
      simp only [spotsOk,force_eq,Bool.and_eq_true]
      refine ⟨h 0 b s rfl rfl,ih (Nat.succ.inj len) fun k x y hx hy ↦ ?_⟩
      have e : j+1+k = j+(k+1) := by omega
      rw [e]
      exact h (k+1) x y hx hy

theorem lines_of {f : ℕ → ℕ → ℕ} {F : List Shard} {ms as : List Mark} : ∀ {ls : List Line} {i : ℕ},
    ls.length = as.length → (∀ k a l, as[k]? = some a → ls[k]? = some l →
      lineOk a (f (i+k)) F (ms.take (i+k+1)) l = true) → linesOk f F ms i as ls = true := by
  induction as with
  | nil =>
    intro ls i len _
    rw [List.length_nil] at len
    rw [List.length_eq_zero_iff.mp len]
    rfl
  | cons a as ih =>
    intro ls i len h
    cases ls with
    | nil => cases len
    | cons l ls =>
      simp only [linesOk,force_eq,Bool.and_eq_true]
      refine ⟨h 0 a l rfl rfl,ih (Nat.succ.inj len) fun k x y hx hy ↦ ?_⟩
      have e : i+1+k = i+(k+1) := by omega
      rw [e]
      exact h (k+1) x y hx hy

/-! ## One lane -/

/-- The page that a computed value holds, and its four numbers for one lane. -/
theorem lane_is {q P L : Bank} {i n m k v : ℕ} (hk : k < m) (hm : m ≤ 64) (cap : quotesVal q i n k ≤ v)
    (ps : List Page) : LaneIs (markAt P i) (markAt P (64*n+k)) v 1 {ownVal P i with pages := ps}
      (pageVal q P L (ownVal P i) i n m).1 k := by
  have k64 : k < 64 := by omega
  have nk : (64*n+k)/64 = n := by omega
  have mk : (64*n+k)%64 = k := by omega
  have cutx (s : ℕ) : Matched.field (slice (P.get n) s 4096) 64 k = slice (P.get n) (s+64*k) 64 := by
    rw [field_eq,slice_slice (by omega)]
  have plus : Matched.field (spreadVal (quotesVal q i n) m 0 0).1 192 k = quotesVal q i n k*2^37 := by
    rw [spread_pack,field_eq]
    change slice (0*_+Tier.pack 192 _ m) _ _ = _
    rw [Nat.zero_mul,Nat.zero_add]
    exact cut_pack (fun j _ ↦ by have h := quote_lt q i n j; omega) hk
  rw [pageVal,computed_page]
  refine ⟨?_,?_,?_,?_⟩
  · rw [own_raw]
    rfl
  · change Matched.field (slice (P.get n) 0 4096) 64 k = _
    rw [cutx,Nat.zero_add,markAt,nk,mk]
  · change signed (Matched.field (slice (P.get n) 4096 4096) 64 k)*(ownVal P i).x+
      signed (Matched.field (slice (P.get n) 8192 4096) 64 k)*(ownVal P i).y = _
    rw [cutx,cutx,own_raw]
    change _ = (markAt P i).x*(markAt P (64*n+k)).x+(markAt P i).y*(markAt P (64*n+k)).y
    rw [mul_comm (markAt P i).x,mul_comm (markAt P i).y]
    simp only [markAt,nk,mk]
    rfl
  · unfold Page.credit Page.debit
    dsimp only
    rw [plus,field_zero,field_zero,own_raw]
    dsimp only
    have two : (2:ℕ)^37 = Matched.Axes.S := rfl
    rw [two]
    calc Matched.B*(quotesVal q i n k*Matched.Axes.S)*Matched.D^3+0*0*Matched.Axes.S*Matched.B*1
        = quotesVal q i n k*(Matched.D^3*Matched.Axes.S*Matched.B*1) := by ring
      _ ≤ v*(Matched.D^3*Matched.Axes.S*Matched.B*1) := Nat.mul_le_mul_right _ cap
      _ ≤ _ := Nat.le_add_right _ _

/-! ## Pages, columns and shards at their positions -/

theorem page_at {g j : ℕ} (h : j ≤ 4*g+3) : ∃ m, (pages g)[j/64]? = some (j/64,m) ∧ j%64 < m ∧ m ≤ 64 := by
  have len : ((List.range (g/16)).map fun n ↦ (n,64)).length = g/16 := by
    rw [List.length_map,List.length_range]
  rcases Nat.lt_or_ge (j/64) (g/16) with lt|ge
  · refine ⟨64,?_,by omega,Nat.le_refl _⟩
    rw [pages,List.getElem?_append_left (by rw [len]; exact lt),List.getElem?_map,List.getElem?_range lt]
    rfl
  · have e : j/64 = g/16 := by omega
    refine ⟨4*(g%16)+4,?_,by omega,by omega⟩
    rw [pages,List.getElem?_append_right (by rw [len]; exact ge),len,e,Nat.sub_self]
    rfl

theorem spot_ok {q P L : Bank} {f : ℕ → ℕ → ℕ} {i j : ℕ} (le : j ≤ i)
    (cap : quotesVal q i (j/64) (j%64) ≤ f i j) : spotOk (markAt P i) (markAt P j) (f i j) 1
      {ownVal P i with pages := ((pages (i/4)).map fun x ↦ pageVal q P L (ownVal P i) i x.1 x.2).map Prod.fst}
        ⟨j/64,j%64⟩ = true := by
  obtain ⟨m,at_,lt,small⟩ := page_at (g := i/4) (j := j) (by omega)
  have page : (((pages (i/4)).map fun x ↦ pageVal q P L (ownVal P i) i x.1 x.2).map Prod.fst)[j/64]? =
      some (pageVal q P L (ownVal P i) i (j/64) m).1 := by
    rw [List.getElem?_map,List.getElem?_map,at_]
    rfl
  have e : 64*(j/64)+j%64 = j := by omega
  have lane := lane_is (q := q) (P := P) (L := L) (i := i) (n := j/64) lt small cap
    (((pages (i/4)).map fun x ↦ pageVal q P L (ownVal P i) i x.1 x.2).map Prod.fst)
  rw [e] at lane
  have n : (pageVal q P L (ownVal P i) i (j/64) m).1.n = m := by rw [pageVal,computed_page]
  unfold spotOk
  simp only [page,Bool.and_eq_true]
  exact ⟨by rw [n]; exact Nat.blt_eq.mpr lt,laneOk_iff.mpr lane⟩

theorem marks_get {P : Bank} {i : ℕ} (hi : i < 2400) : (marks P)[i]? = some (markAt P i) := by
  rw [marks,List.getElem?_map,List.getElem?_range hi]
  rfl

theorem line_ok {q P L : Bank} {f : ℕ → ℕ → ℕ} {g k i : ℕ} (lo : g ≤ i/4) (hi : i/4 < g+k) (small : i < 2400)
    (cap : ∀ j ≤ i, quotesVal q i (j/64) (j%64) ≤ f i j) :
    lineOk (markAt P i) (f i) ((packs q P L g k).map Pack.shard) ((marks P).take (i+1)) (lineAt g i) = true := by
  have shard : ((packs q P L g k).map Pack.shard)[i/4-g]? = some (pack q P L (i/4)).shard := by
    rw [packs,List.getElem?_map,List.getElem?_map,List.getElem?_range (by omega)]
    change some (pack q P L (g+(i/4-g))).shard = _
    rw [Nat.add_sub_of_le lo]
  have row : (rows (i/4))[i%4]? = some i := by
    have h : i%4 < 4 := Nat.mod_lt _ (by decide)
    have e : 4*(i/4)+i%4 = i := Nat.div_add_mod i 4
    unfold rows
    generalize i/4 = u at *
    generalize i%4 = v at *
    subst e
    have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> rfl
  have col : (pack q P L (i/4)).shard.cols[i%4]? =
      some {ownVal P i with pages := ((pages (i/4)).map fun x ↦ pageVal q P L (ownVal P i) i x.1 x.2).map Prod.fst} := by
    change (((rows (i/4)).map fun i' ↦ tie (ownVal P i') ((pages (i/4)).map fun x ↦
      pageVal q P L (ownVal P i') i' x.1 x.2)).map Prod.fst)[i%4]? = _
    rw [List.getElem?_map,List.getElem?_map,row]
    rfl
  unfold lineOk
  simp only [lineAt,shard,col]
  refine spots_of ?_ fun j b s hb hs ↦ ?_
  · rw [List.length_map,List.length_range,List.length_take,marks,List.length_map,List.length_range]
    omega
  · have lt : j < i+1 := by
      have h := (List.getElem?_eq_some_iff.mp hs).1
      rwa [List.length_map,List.length_range] at h
    rw [List.getElem?_take_of_lt lt,marks_get (by omega)] at hb
    rw [List.getElem?_map,List.getElem?_range lt] at hs
    cases hb
    cases hs
    rw [Nat.zero_add]
    exact spot_ok (by omega) (cap j (by omega))

/-- **`linesOk` for rows `4*g, …, 4*(g+k)-1` when `g+k ≤ 600`**, given quote bounds for all `j ≤ i < 2400`. -/
theorem lines_ok {q P L : Bank} {f : ℕ → ℕ → ℕ} {g k : ℕ} (room : g+k ≤ 600)
    (cap : ∀ i < 2400, ∀ j ≤ i, quotesVal q i (j/64) (j%64) ≤ f i j) :
    linesOk f ((packs q P L g k).map Pack.shard) (marks P) (4*g) (((marks P).drop (4*g)).take (4*k)) (lines g k) =
      true := by
  have len : (marks P).length = 2400 := by rw [marks,List.length_map,List.length_range]
  refine lines_of ?_ fun t a l ha hl ↦ ?_
  · rw [lines,List.length_map,List.length_range,List.length_take,List.length_drop,len]
    omega
  · have lt : t < 4*k := by
      have h := (List.getElem?_eq_some_iff.mp hl).1
      rwa [lines,List.length_map,List.length_range] at h
    rw [List.getElem?_take_of_lt lt,List.getElem?_drop,marks_get (by omega)] at ha
    rw [lines,List.getElem?_map,List.getElem?_range lt] at hl
    cases ha
    cases hl
    exact line_ok (by omega) (by omega) (by omega) (cap _ (by omega))

/-! ## The quote of a page is the quote of the table -/

/-- Every number of the bank has at most `w` bits. -/
noncomputable def fits (w : Nat) (t : Bank) : Bool :=
  Bank.rec (motive := fun _ ↦ Bool) (fun _ r ↦ Nat.blt r (Nat.pow 2 w)) (fun _ _ _ l r ↦ l && r) t

theorem fits_get {w : ℕ} {t : Bank} (ok : fits w t = true) (k : ℕ) : t.get k < 2^w := by
  induction t with
  | slot a r =>
    change (bif Nat.beq a k then some r else none).getD 0 < 2^w
    cases Nat.beq a k
    · exact Nat.two_pow_pos w
    · exact Nat.blt_eq.mp ok
  | fork p l r left right =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (show (fits w l && fits w r) = true from ok)
    change (bif Nat.ble k p then l.find k else r.find k).getD 0 < 2^w
    cases Nat.ble k p
    · exact right b
    · exact left a

theorem shift_slice {w a s n : ℕ} : slice (Nat.shiftRight w a) s n = slice w (a+s) n := by
  change slice (w >>> a) s n = _
  rw [slice_eq,slice_eq,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,← pow_add]

set_option exponentiation.threshold 6000 in
/-- The three words of a full page hold the same fields as the table. -/
theorem quote_eq {q : Bank} (fit : fits 2560 q = true) {i j : ℕ} (le : j ≤ i) :
    quotesVal q i (j/64) (j%64) = quote q i j := by
  have e : 64*(j/64)+j%64 = j := by omega
  have lt : j%64 < 64 := Nat.mod_lt _ (by decide)
  generalize j/64 = n at *
  generalize j%64 = k at *
  subst e
  simp only [quotesVal,quotes,atNat_eq]
  cases Nat.ble (Nat.add (Nat.mul 64 n) 63) i with
  | false =>
    simp only [Bool.cond_false,id]
    change pair q i (64*n+k) = _
    rw [pair,Nat.ble_eq.mpr le,Bool.cond_true]
  | true =>
    simp only [Bool.cond_true,id,strip,quote,atNat_eq]
    change slice (Nat.shiftRight (Nat.add (q.get ((i*(i+1)/2+64*n)/32)) (Nat.add
        (Nat.shiftLeft (q.get ((i*(i+1)/2+64*n)/32+1)) 2560) (Nat.shiftLeft (q.get ((i*(i+1)/2+64*n)/32+2)) 5120)))
          (80*((i*(i+1)/2+64*n)%32))) (80*k) 80 =
      slice (q.get ((i*(i+1)/2+(64*n+k))/32)) (80*((i*(i+1)/2+(64*n+k))%32)) 80
    generalize i*(i+1)/2 = u
    obtain ⟨w,hw⟩ : ∃ w : ℕ → ℕ, ∀ r, w r = q.get ((u+64*n)/32+r) := ⟨_,fun _ ↦ rfl⟩
    have three : Nat.add (q.get ((u+64*n)/32)) (Nat.add (Nat.shiftLeft (q.get ((u+64*n)/32+1)) 2560)
        (Nat.shiftLeft (q.get ((u+64*n)/32+2)) 5120)) = Tier.pack 2560 w 3 := by
      have sl (x y : ℕ) : Nat.shiftLeft x y = x*2^y := Nat.shiftLeft_eq x y
      rw [sl,sl]
      simp only [Tier.pack,hw,Nat.add_zero]
      change q.get _ + (q.get _*2^2560+q.get _*2^5120) = 0+q.get _*2^0+q.get _*2^2560+q.get _*2^5120
      rw [pow_zero,Nat.mul_one,Nat.zero_add,Nat.add_assoc]
    rw [three,shift_slice]
    obtain ⟨t,ht⟩ : ∃ t, t = (u+64*n)%32+k := ⟨_,rfl⟩
    have t3 : t/32 < 3 := by omega
    have a1 : 80*((u+64*n)%32)+80*k = 2560*(t/32)+80*(t%32) := by omega
    have a2 : (u+(64*n+k))/32 = (u+64*n)/32+t/32 := by omega
    have a3 : (u+(64*n+k))%32 = t%32 := by omega
    rw [a1,a2,a3,← slice_slice (n := 2560) (by omega),cut_pack (fun r _ ↦ by rw [hw]; exact fits_get fit _) t3,hw]

/-- The premise `cap` of `lines_ok` for the quote table itself. -/
theorem quote_of {q : Bank} (fit : fits 2560 q = true) : ∀ i < 2400, ∀ j ≤ i,
    quotesVal q i (j/64) (j%64) ≤ quote q i j := fun _ _ _ le ↦ Nat.le_of_eq (quote_eq fit le)

end Domino.Motif.PageCells.Lines
