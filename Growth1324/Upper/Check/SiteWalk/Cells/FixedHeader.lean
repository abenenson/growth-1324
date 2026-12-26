import Growth1324.Upper.Check.Contours.Close.ComputedPlan
import Growth1324.Upper.Check.Walks.HeaderPayments
import Growth1324.Upper.Check.Production.Raw.RawTests
import Growth1324.Upper.Check.SiteWalk.Cells.LaneCells

/-! The fixed header of a tier: root word, positive products, lane count, both starts, square room.
The starts read one site of the features, the close matrix and the upward table, but no fold and
no close word. `head_ok` is the test `RawJoin.Head.check` in the shape of the packet's head. -/

namespace PacketFields
open Packed Word22 Folded Folded.Order Folded.Order.Arithmetic Assembly CloseRule
open TableCodec (Bank modes dotAt upAt)

/-! ## Evaluation -/

/-- The three constant words and the padding of the root, for height `h` over all lanes. -/
def wordsOK (m h offsets mask blank root : ℕ) : Bool :=
  decide (offsets = pile 192 (fill ((2*m+1)*7+(2*m+1))
    fun j => if j % (2*m+1) = 2*m then 2^30-1 else 2^29) h 0) &&
  (decide (mask = pile 192 (fill ((2*m+1)*7+(2*m+1)) fun _ => 2^30-1) h 0) &&
  (decide (blank = pile 192 (fill (2*m+1) fun _ => 2^161) h 0) &&
    Fused.maskedWord 162 ((2*m+1)*7+(2*m+1)) root))

/-- Scale and dual at column `j`, from their packed rows. -/
def pairOK (S T j : ℕ) : Bool :=
  decide (0 < short S j ∧ 0 < short T j ∧ 2^80 ≤ short S j * short T j)

/-- The rounded close product at site `i`, with the lane cut out of the matrix first. -/
def nearAt (φ M : Bank) (k i l r : ℕ) : ℤ :=
  rd 60 .nearest (total k fun j =>
    TableCodec.phi φ i j * long (cut (M.part 0) (128*(8*k)) l) (k*r+j))

def laneOK (φ M : Bank) (k m i q root l : ℕ) : Bool :=
  decide (∀ r : Fin 8, valueAt 192 ((2*m+1)*r.val+l) (2^161) root =
    initial .nearest q (fun a => nearAt φ M k i l a.val) r)

def topOK (φ c : Bank) (m i q root : ℕ) : Bool :=
  decide (∀ r : Fin 8, valueAt 192 ((2*m+1)*r.val+2*m) (2^161) root =
    initial .up q (fun a => rd 30 .up (upAt φ c i a.val)) r)

/-! ## Correctness -/

theorem root_ok {m h offsets mask blank root : ℕ} {W : Contour.State → Literal → ℕ}
    (tall : (2*m+1)*7+(2*m+1) ≤ 2^h) (ok : wordsOK m h offsets mask blank root = true) :
    Fused.rootOK ⟨162,2*m+1,2^161,modes m,offsets,mask,blank,root,W⟩ = true := by
  simp only [wordsOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨ho,hl,hz,hr⟩ := ok
  refine decide_eq_true ⟨decide_eq_true ⟨show 0 < 162 by decide,?_,?_⟩,?_,
    ⟨by positivity,by norm_num [base]⟩,hr⟩
  · change (offsets : ℤ) = pack 192 ((2*m+1)*7+(2*m+1)) fun j => delta 30 (modes m j)
    rw [ho,fill_eq tall,cast_digits]
    refine pack_eq fun j _ => ?_
    unfold modes
    split_ifs <;> norm_num [delta,base]
  · change mask = low 192 ((2*m+1)*7+(2*m+1)) 30
    rw [hl,fill_eq tall]
    rfl
  · change (blank : ℤ) = pack 192 (2*m+1) fun _ => 0 + 2^161
    rw [hz,fill_eq (by omega),cast_digits]
    exact pack_eq fun j _ => by norm_num

theorem near_eq {φ M : Bank} (st : M.stride = 128) (bi : M.bias = 2^127) {k m i l r : ℕ}
    (hl : l < m) (hr : r < 8) (size : 8*k*m ≤ M.total) (one : M.total ≤ M.per) :
    nearAt φ M k i l r = rd 60 .nearest (dotAt φ M k i r l) := by
  refine congrArg _ (total_congr fun j hj => ?_)
  have a : k*r+j < 8*k := by nlinarith
  rw [one_part st bi a (inside hl a size) one]

variable {φ M c : Bank} {k m r h q i offsets mask blank root : ℕ}
  {W : Contour.State → Literal → ℕ} {scale dual : Col k → ℤ} {B : Book}

/-- **The header test of the packet's head,** from the packed checks. -/
theorem head_ok (st : M.stride = 128) (bi : M.bias = 2^127) (size : 8*k*m ≤ M.total)
    (one : M.total ≤ M.per) (tall : (2*m+1)*7+(2*m+1) ≤ 2^h) (lanes : r+8*k ≤ 174)
    (he : RawJoin.rim.val = i) (hq : B.q ao = q)
    (words : wordsOK m h offsets mask blank root = true)
    (pairs : ∀ y, 0 < scale y ∧ 0 < dual y ∧ 2^80 ≤ scale y * dual y)
    (near : ∀ l, l < m → laneOK φ M k m i q root l = true)
    (top : topOK φ c m i q root = true) (room : squareRoom 192 m 90 = true) :
    decide (Fused.rootOK ⟨162,2*m+1,2^161,modes m,offsets,mask,blank,root,W⟩ = true ∧
      positiveOK scale dual = true ∧
      Fintype.card (Fin r) + 8 * Fintype.card (Fin k) ≤ 174 ∧
      (∀ l : Fin m, Fused.startOK ⟨162,2*m+1,2^161,modes m,offsets,mask,blank,root,W⟩
        SiteIndex.numbering B l.val .nearest (fun w : Signed.Reserve 16796 =>
          rd 60 .nearest (dotAt φ M k RawJoin.rim.val w.1.val l.val)) = true) ∧
      Fused.startOK ⟨162,2*m+1,2^161,modes m,offsets,mask,blank,root,W⟩
        SiteIndex.numbering B (2*m) .up (fun w : Signed.Reserve 16796 =>
          rd 30 .up (upAt φ c RawJoin.rim.val w.1.val)) = true ∧
      (2*m < 2*m+1 ∧ squareRoom (30+162) m 90 = true)) = true := by
  refine decide_eq_true ⟨root_ok tall words,decide_eq_true pairs,by simpa using lanes,
    fun l => ?_,?_,Nat.lt_succ_self _,room⟩
  · have hl := l.isLt
    have ok := of_decide_eq_true (near l.val hl)
    have rows : (fun a : Fin 8 => nearAt φ M k i l.val a.val) =
        Y8 SiteIndex.numbering (fun w : Signed.Reserve 16796 =>
          rd 60 .nearest (dotAt φ M k RawJoin.rim.val w.1.val l.val)) ao := by
      funext a
      rw [near_eq st bi hl a.isLt size one,Y8,he]
    rw [rows] at ok
    refine decide_eq_true ?_
    rw [hq]
    refine ⟨show l.val < 2*m+1 by omega,fun a => ?_,ok⟩
    change modes m ((2*m+1)*a.val+l.val) = _
    rw [modes,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega),ite_eq_right (by omega)]
  · have ok := of_decide_eq_true top
    have rows : (fun a : Fin 8 => rd 30 .up (upAt φ c i a.val)) =
        Y8 SiteIndex.numbering (fun w : Signed.Reserve 16796 =>
          rd 30 .up (upAt φ c RawJoin.rim.val w.1.val)) ao := by
      funext a
      rw [Y8,he]
    rw [rows] at ok
    refine decide_eq_true ?_
    rw [hq]
    refine ⟨show 2*m < 2*m+1 by omega,fun a => ?_,ok⟩
    change modes m ((2*m+1)*a.val+2*m) = _
    rw [modes,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega),ite_eq_left rfl]

end PacketFields
