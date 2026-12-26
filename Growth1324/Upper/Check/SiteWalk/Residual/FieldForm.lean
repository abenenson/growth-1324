import Growth1324.Upper.Check.SiteWalk.Residual.ResidualTest
import Growth1324.Upper.Check.SiteWalk.Residual.CoefficientSlices

/-! The residual site test in the form of the field `sites`: the test `RawJoin.Bank.siteOK` on the
packet's own rows, copy vectors and policies. `z` stands for `Decode.mapZ` of the packet. -/
namespace PacketFields
open Packed Word22 Assembly Coefficient
open TableCodec (Bank copyH copyU copyZ embed phi)
open PayTab (Tab)

/-! ### Signs -/

variable {B s : ℕ} in
theorem site_signs {φ : Bank} {P : Policy} (lo : 0 < P.width) (hi : P.width ≤ 20) (off : P.offset = 2)
    {i : ℕ} {f : Row} (un : ∀ j : Field, f j = (phi φ i j.val : ℚ) / 2^40)
    (hf : ∀ j, j < 26 → feat B s j = phi φ i j) (ok : signsOK B s = true) :
    siteOK P f = true := by
  obtain ⟨one,more⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨sg,small⟩ := Bool.and_eq_true_iff.mp more
  exact policy_ok (F := feat B s) lo hi off (fun j => by rw [un,hf _ j.isLt])
    (of_decide_eq_true one) (fun j hj => of_decide_eq_true (each_iff.mp sg j hj))
    (of_decide_eq_true small)

/-! ### Rows -/

/-- `RawJoin.Bank.signed` over the packet's rows, which are lists of 26 features. -/
def cached (φ : Bank) (i : Fin 16796) (j : Fin 26) : ℤ :=
  ((((Tab.fill (TableCodec.natRow φ 26) 15 0).get [] 15 i.val)[j.val]?.getD 0 : ℕ) : ℤ) - 2^42

/-- Every row has 26 entries, so no entry of a row is the default. -/
theorem row_length (φ : Bank) (i : ℕ) : (TableCodec.natRow φ 26 i).length = 26 := by
  rw [TableCodec.natRow,List.length_map,List.length_range]

theorem cached_phi (φ : Bank) (i : Fin 16796) (j : Fin 26) : cached φ i j = phi φ i.val j.val := by
  have hi : i.val < 2^15 := lt_trans i.isLt (by decide)
  rw [cached,Tab.read,ite_eq_left hi,Nat.zero_add,TableCodec.natRow,List.getElem?_map,
    List.getElem?_range j.isLt]
  rfl

/-! ### Copy vectors -/

/-- `PacketJoin.copyRow`, `copyU` and `copyZ`. -/
def mapRow (z : ℕ → ℤ) (i j : ℕ) : ℤ :=
  if i < 10 then z (42136+10*i+j) else if i-10 = j then z (42236+j) else 0

def mapU (z : ℕ → ℤ) (φ : Bank) (i a : ℕ) : ℤ :=
  (total 10 (fun j => z (42256+10*a+j) * phi φ i (10+j)) + 2^39) / 2^40

def mapPart (z : ℕ → ℤ) (φ : Bank) (i a : ℕ) : ℚ :=
  if a < 10 then (mapU z φ i a : ℚ) / 2^40
  else ((2^40 * phi φ i a - total 10 fun d => z (42136+10*d+(a-10)) * mapU z φ i d : ℤ) : ℚ) /
    ((2^40 * z (42236+(a-10)) : ℤ) : ℚ)

/-- `PacketJoin.move`. The layout `L` supplies the fields that this test does not read. -/
def mapMove (z : ℕ → ℤ) (φ : Bank) (V : FreeRound.Vec) (L : CopyZ.Layout 20) (dest : ℕ → ℕ → ℤ)
    (label : ℕ → ℤ) : Unified.Move where
  m := 20
  layout := { L with
    h := 40
    e := 40
    H := fun i j => if 10 ≤ j.val ∧ j.val < 20 then mapRow z i.val (j.val-10) else 0
    V := V }
  z := fun i a => mapPart z φ i.val a.val
  dest := dest
  label := label

/-- The copy tables are runs of entries. -/
structure Agrees (c : Copies) (z : ℕ → ℤ) (V : FreeRound.Vec) : Prop where
  H : ∀ i, i < 100 → c.H.int i = z (42136+i)
  S : ∀ i, i < 10 → c.S.int i = z (42236+i)
  G : ∀ i, i < 100 → c.G.int i = z (42256+i)
  W : ∀ i, i < 7 → c.W.int i = z (32112+i)
  V : ∀ j, V j = if j.val = 0 then z 32112 else if j.val < 20 then 0 else z (32112+(j.val-19))

variable {c : Copies} {z : ℕ → ℤ} {V : FreeRound.Vec} {φ : Bank}

theorem map_u (h : Agrees c z V) (i : ℕ) {a : ℕ} (ha : a < 10) :
    mapU z φ i a = copyU φ c.G 10 i a := by
  have e : (total 10 fun j => z (42256+10*a+j) * phi φ i (10+j)) =
      total (20-10) fun j => c.G.int ((20-10)*a+j) * phi φ i (10+j) :=
    CloseRule.total_congr fun j hj => by rw [h.G _ (by omega),Nat.add_assoc]
  rw [mapU,copyU,e]

theorem map_h (h : Agrees c z V) (a : ℕ) (ha : a < 20) (j : Fin 26) :
    (if 10 ≤ j.val ∧ j.val < 20 then mapRow z a (j.val-10) else 0) = copyH c.H c.S 10 10 a j := by
  by_cases hj : 10 ≤ j.val ∧ j.val < 20
  · rw [copyH,ite_eq_left hj,ite_eq_left hj,mapRow]
    by_cases low : a < 10
    · rw [ite_eq_left low,ite_eq_left low,h.H _ (by omega),Nat.add_assoc]
    · rw [ite_eq_right low,ite_eq_right low]
      by_cases e : a-10 = j.val-10
      · rw [ite_eq_left e,ite_eq_left e,h.S _ (by omega),e]
      · rw [ite_eq_right e,ite_eq_right e]
  · rw [copyH,ite_eq_right hj,ite_eq_right hj]

theorem map_moves (h : Agrees c z V) (L : CopyZ.Layout 20) (dest : ℕ → ℕ → ℤ) (label : ℕ → ℤ) :
    Moves φ c (Unified.transfer (mapMove z φ V L dest label)) := by
  refine ⟨rfl,fun a => ?_,?_,fun i a => ?_⟩
  · exact congrArg (dyad 40) (funext (map_h h a.val a.isLt))
  · change dyad 40 V = _
    refine congrArg _ (funext fun j => ?_)
    have lt := j.isLt
    rw [h.V,embed]
    by_cases h0 : j.val = 0
    · rw [ite_eq_left h0,ite_eq_left h0,h.W 0 (by omega)]
    rw [ite_eq_right h0,ite_eq_right h0]
    by_cases h1 : j.val < 20
    · rw [ite_eq_left h1,ite_eq_right (by omega)]
    · rw [ite_eq_right h1,ite_eq_left (by omega),Nat.zero_add,h.W _ (by omega)]
  · change mapPart z φ i.val a.val = _
    have ha : a.val < 20 := a.isLt
    rw [mapPart,copyZ]
    by_cases low : a.val < 10
    · rw [ite_eq_left low,ite_eq_left low,map_u h i.val low]
    · have e : (total 10 fun d => z (42136+10*d+(a.val-10)) * mapU z φ i.val d) =
          total 10 fun d => c.H.int ((20-10)*d+(a.val-10)) * copyU φ c.G 10 i.val d :=
        CloseRule.total_congr fun d hd => by
          rw [h.H _ (by omega),map_u h i.val hd,Nat.add_assoc]
      rw [ite_eq_right low,ite_eq_right low,e,h.S _ (by omega),
        show 10+(a.val-10) = a.val by omega]

/-! ### Sites -/

/-- `RawJoin.Bank.siteOK`. -/
def mapSite (P : Bool → Policy) (M : Unified.Move) (φ : Bank) (i : Fin 16796) : Bool :=
  let f := unpack (cached φ i)
  BoundaryParts.transferAt (P true) (Unified.transfer M) f i &&
    decide (∀ t, siteOK (P t) f = true)

theorem raw_copy {M : Transfer 16796} (mv : Moves φ c M) {P : Policy} (hw : P.width = 10)
    (w : Sized c) (d : diagOK c = true) {i : Fin 16796} {f : Row} {B s : ℕ}
    (un : ∀ j : Field, f j = (phi φ i.val j.val : ℚ) / 2^40)
    (hf : ∀ j, j < 26 → feat B s j = phi φ i.val j) (ok : copyOK c B s = true) :
    BoundaryParts.transferAt P M f i = true := by
  obtain ⟨sign,size⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hs,hS⟩ := Bool.and_eq_true_iff.mp d
  have a : (total 6 fun j => feat B s (20+j) * c.W.int (1+j)) =
      total 6 fun j => phi φ i.val (20+j) * c.W.int (1+j) :=
    CloseRule.total_congr fun j hj => by rw [hf _ (by omega)]
  have e : eAt c B s = phi φ i.val 0 * c.W.int 0 +
      total 6 fun j => phi φ i.val (20+j) * c.W.int (1+j) := by
    rw [eAt,hf 0 (by omega),a]
  have u : total 10 (fun a => uAt c B s a ^ 2) = total 10 fun a => copyU φ c.G 10 i.val a ^ 2 :=
    CloseRule.total_congr fun a ha => by rw [u_eq w hf ha]
  have v : total 10 (fun j => numAt c B s j ^ 2) = total 10 fun j => rest c φ i.val j ^ 2 :=
    CloseRule.total_congr fun a ha => by rw [num_eq w hf ha]
  have size := of_decide_eq_true size
  rw [u,v] at size
  exact transfer_ok mv hw un (of_decide_eq_true hs)
    (fun j hj => of_decide_eq_true (each_iff.mp hS j hj)) e (of_decide_eq_true sign) size

/-- `PacketJoin.policy`. -/
def mapPolicy (t : Bool) : Policy := ⟨cond t 10 20,((2 : ℕ) : ℤ)⟩

theorem map_site (h : Agrees c z V) (L : CopyZ.Layout 20) (dest : ℕ → ℕ → ℤ) (label : ℕ → ℤ)
    (w : Sized c) (d : diagOK c = true) {i : Fin 16796} {B s : ℕ}
    (hf : ∀ j, j < 26 → feat B s j = phi φ i.val j) (ok : siteTest c B s = true) :
    mapSite mapPolicy (mapMove z φ V L dest label) φ i = true := by
  obtain ⟨signs,copy⟩ := Bool.and_eq_true_iff.mp ok
  have un (j : Field) : unpack (cached φ i) j = (phi φ i.val j.val : ℚ) / 2^40 := by
    rw [unpack,cached_phi,ExactGap.price,ExactGap.U,Int.cast_pow,Int.cast_ofNat]
  have wide : (mapPolicy true).width = 10 := rfl
  have lo (t : Bool) : 0 < (mapPolicy t).width := by cases t <;> decide
  have hi (t : Bool) : (mapPolicy t).width ≤ 20 := by cases t <;> decide
  have offs (t : Bool) : (mapPolicy t).offset = 2 := by cases t <;> decide
  have one := raw_copy (map_moves h L dest label) wide w d un hf copy
  have two (t : Bool) : siteOK (mapPolicy t) (unpack (cached φ i)) = true :=
    site_signs (lo t) (hi t) (offs t) un hf signs
  unfold mapSite
  exact Bool.and_eq_true_iff.mpr ⟨one,decide_eq_true two⟩

end PacketFields
