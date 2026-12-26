import Growth1324.Upper.Check.Rows.Decode.RowDecoder
import Growth1324.Upper.Check.Keys.Production.Store.FullerStores

/-! A partial store whose row words are computed from the first chunks of the edge file and of
the owner file, as the packet computes them. A row beyond those chunks reads as the zero word. -/
namespace PriceKey
open Graph.Binding.KeyPack Word22
open PayTab (Tab)
open Decode (File)

noncomputable section

/-- The packet's row word (`PacketJoin.rowJ`) as a function of the two files that it reads. -/
def wordOf (E O : File) (b : Nat) : Nat :=
  Nat.add (P9Leaf.force (E.get Decode.edgeBytes b) fun e => Decode.join 22 (Decode.laneE e) 8)
    (Nat.mul (Nat.pow 2 176) (P9Leaf.force (E.get Decode.edgeBytes b) fun e =>
      Nat.add (Nat.add (Decode.useE e) (Nat.mul 256 (Decode.uscE e)))
        (Nat.add (cond (Decode.tierE e) 65536 0)
          (Nat.mul 131072 (P9Leaf.field 32 (O.get 4 b) 0)))))

/-- The packet's joined store. -/
def whole (A B : Tab Nat) (E O : File) : Joint where
  one := fun i => strict i fun i => A.get (2^193-1) 19 i
  oct := fun a => strict a fun a => B.get (2^312-1) 19 a
  row := fun b => strict b (wordOf E O)

/-- Absent bare and octet words read as zero. Rows below `lim` use `wordOf`, and rows at or above `lim` read as zero. -/
def partly (A B : Tab Nat) (E O : File) (lim : Nat) : Joint where
  one := fun i => strict i fun i => A.get 0 19 i
  oct := fun a => strict a fun a => B.get 0 19 a
  row := fun b => strict b fun b => cond (Nat.blt b lim) (wordOf E O b) 0

end

/-- `F` has the sizes of `E` and its first `c` chunks. -/
structure Heads (E F : File) (c : Nat) : Prop where
  n : F.n = E.n
  per : F.per = E.per
  chunk : ∀ k, k < c → F.chunk k = E.chunk k

variable {E O E' O' : File} {A B A' B' : Tab Nat} {c d lim : Nat}

theorem Heads.get (h : Heads E E' c) {b : Nat} (hb : b < E.per*c) (bytes : Nat) :
    E'.get bytes b = E.get bytes b := by
  have k : E'.chunk (Nat.div b E.per) = E.chunk (Nat.div b E.per) :=
    h.chunk _ (Nat.div_lt_of_lt_mul hb)
  unfold Decode.File.get
  rw [h.n,h.per,k]

/-- The packet's store contains the partial store. The premises place the parts and chunks. -/
theorem partly_sub (one : Under 19 A A') (oct : Under 19 B B') (edge : Heads E E' c)
    (owner : Heads O O' d) (le : lim ≤ E.per*c) (le' : lim ≤ O.per*d) :
    Sub (partly A B E O lim) (whole A' B' E' O') := by
  refine ⟨fun i => ?_,fun a => ?_,fun b => ?_⟩
  · simp only [partly,whole,strict_eq]
    exact one.get _ i
  · simp only [partly,whole,strict_eq]
    exact oct.get _ a
  · simp only [partly,whole,strict_eq]
    cases h : Nat.blt b lim with
    | false => exact .inl rfl
    | true =>
      have lt := Nat.blt_eq.mp h
      refine .inr ?_
      change wordOf E O b = wordOf E' O' b
      unfold wordOf
      rw [edge.get (Nat.lt_of_lt_of_le lt le),owner.get (Nat.lt_of_lt_of_le lt le')]

/-- A store without octets and rows, for tests that read bare source words only. -/
theorem bare_sub {K : Joint} {f : Nat} (one : Under 19 A A')
    (read : ∀ i, K.one i = A'.get f 19 i) : Sub (thin A (.leaf 0) (.leaf 0)) K := by
  refine ⟨fun i => ?_,fun a => .inl ?_,fun b => .inl ?_⟩
  · rw [read]
    simp only [thin,strict_eq]
    exact one.get f i
  · simp only [thin,strict_eq]
    rfl
  · simp only [thin,strict_eq]
    rfl

end PriceKey
