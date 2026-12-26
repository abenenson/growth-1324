import Growth1324.Upper.Check.Keys.Production.Store.ComputedRows

/-! The packet's row word by a cheaper route, equal to `wordOf` for all files and all blocks.

An edge record starts with its tier and use mask, so many records agree in their low 64 bits. Here no
step carries a whole record. The codes and the head of the record are cut out first, and each
is handed on as a numeral of its own. -/
namespace PriceKey
open Graph.Binding.KeyPack Word22
open PayTab (Tab)
open Decode (File)

noncomputable section

/-- One code of the code part, moved to its lane. -/
def codeAt (c a p : Nat) : Nat :=
  Nat.mul (Nat.mod (Nat.add (Nat.shiftRight c a) (nat_lit 6918)) (nat_lit 4194304)) p

/-- The graph word from the eight codes. -/
def codesOf (c : Nat) : Nat :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
    (codeAt c (nat_lit 0) (nat_lit 1))
    (codeAt c (nat_lit 32) (nat_lit 0x400000)))
    (codeAt c (nat_lit 64) (nat_lit 0x100000000000)))
    (codeAt c (nat_lit 96) (nat_lit 0x40000000000000000)))
    (codeAt c (nat_lit 128) (nat_lit 0x10000000000000000000000)))
    (codeAt c (nat_lit 160) (nat_lit 0x4000000000000000000000000000)))
    (codeAt c (nat_lit 192) (nat_lit 0x1000000000000000000000000000000000)))
    (codeAt c (nat_lit 224) (nat_lit 0x400000000000000000000000000000000000000))

/-- Use mask, copy mask and tier from the first 96 bits. Few values occur. -/
def headOf (t : Nat) : Nat :=
  Nat.add (Nat.add (Decode.useE t) (Nat.mul 256 (Decode.uscE t))) (cond (Decode.tierE t) 65536 0)

/-- The row word. -/
def fastOf (E O : File) (b : Nat) : Nat :=
  Nat.add (P9Leaf.force (Nat.shiftRight (E.get Decode.edgeBytes b) 96) codesOf)
    (Nat.mul (Nat.pow 2 176)
      (Nat.add (P9Leaf.force (Nat.mod (E.get Decode.edgeBytes b) (Nat.pow 2 96)) headOf)
        (Nat.mul 131072 (P9Leaf.field 32 (O.get 4 b) 0))))

/-- `partly` with that row word. -/
def quickly (A B : Tab Nat) (E O : File) (lim : Nat) : Joint where
  one := fun i => strict i fun i => A.get 0 19 i
  oct := fun a => strict a fun a => B.get 0 19 a
  row := fun b => strict b fun b => cond (Nat.blt b lim) (fastOf E O b) 0

end

theorem code_lane (e s : Nat) :
    codeAt (Nat.shiftRight e 96) (32*s) (2^(22*s)) = Decode.laneE e s * 2^(22*s) := by
  have flat (c a p : Nat) :
      codeAt c a p = (c >>> a + (nat_lit 6918)) % (nat_lit 4194304) * p := rfl
  have named : (nat_lit 6918) = Decode.labelCount := rfl
  have width : (nat_lit 4194304) = 2^22 := rfl
  have shift : (Nat.shiftRight e 96) >>> (32*s) = e >>> (32*(3+s)) := by
    change (e >>> 96) >>> (32*s) = _
    rw [← Nat.shiftRight_add]
    exact congrArg (e >>> ·) (by omega)
  have lane : Decode.laneE e s =
      (e >>> (32*(3+s)) % 2^32 + Decode.labelCount) % 2^22 := rfl
  have cut (x k : Nat) : (x + k) % 2^22 = (x % 2^32 + k) % 2^22 := by omega
  rw [flat,named,width,shift,lane,cut]

theorem codes_eq (e : Nat) :
    codesOf (Nat.shiftRight e 96) = Decode.join 22 (Decode.laneE e) 8 := by
  have sum (f : Nat → Nat) : Decode.join 22 f 8 =
      0 + f 0 * 2^(22*0) + f 1 * 2^(22*1) + f 2 * 2^(22*2) + f 3 * 2^(22*3) + f 4 * 2^(22*4) +
        f 5 * 2^(22*5) + f 6 * 2^(22*6) + f 7 * 2^(22*7) := rfl
  rw [sum,← code_lane,← code_lane,← code_lane,← code_lane,← code_lane,← code_lane,← code_lane,
    ← code_lane,Nat.zero_add]
  rfl

theorem head_eq (e : Nat) : headOf (Nat.mod e (Nat.pow 2 96)) =
    Nat.add (Nat.add (Decode.useE e) (Nat.mul 256 (Decode.uscE e)))
      (cond (Decode.tierE e) 65536 0) := by
  have cut (j : Nat) (h : 32*j+32 ≤ 96) :
      P9Leaf.field 32 (Nat.mod e (Nat.pow 2 96)) j = P9Leaf.field 32 e j :=
    Decode.field_cut (S := 96) h
  unfold headOf Decode.useE Decode.uscE Decode.tierE
  rw [cut 1 (by decide),cut 2 (by decide),cut 0 (by decide)]

/-- **The same word,** for all files and all blocks. -/
theorem fast_eq (E O : File) (b : Nat) : fastOf E O b = wordOf E O b := by
  unfold fastOf wordOf
  rw [Decode.force_eq,Decode.force_eq,Decode.force_eq,Decode.force_eq,codes_eq,head_eq]
  refine congrArg (Nat.add _) (congrArg (Nat.mul _) ?_)
  exact Nat.add_assoc _ _ _

/-- **The same store.** -/
theorem quickly_eq (A B : Tab Nat) (E O : File) (lim : Nat) :
    quickly A B E O lim = partly A B E O lim := by
  simp only [quickly,partly,fast_eq]

end PriceKey
