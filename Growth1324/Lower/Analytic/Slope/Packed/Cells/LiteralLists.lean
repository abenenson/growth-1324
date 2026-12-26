module

public import Growth1324.Lower.Analytic.Slope.Packed.PromotedAnchor.BlockCells
public import Growth1324.Lower.Analytic.Slope.Packed.Cells.OtherSites

/-! # Equality of interval cells with literal lists

A kernel check compares an interval series with a list of integers, coefficient by
coefficient, both ends and the flag. The two are then equal, so the next check may start from the list. No enclosure is
widened and no definition changes. Where the integers come from does not matter: only the kernel checks count. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det Forest
noncomputable section
set_option maxRecDepth 4096

/-! ## 1. Series -/

abbrev Ints := List (ℤ × ℤ)

def cellOfInts (p : ℤ × ℤ) : Num := ⟨⟨p.1,p.2,true⟩⟩
def lit (l : Ints) : Ser 19 Num := ⟨l.map cellOfInts⟩

def sameL : List Num → Ints → Bool
  | [], [] => true
  | a :: l, p :: m => (decide (a.cell.lo = p.1) && (decide (a.cell.hi = p.2) && a.cell.ok)) && sameL l m
  | [], _ :: _ => false
  | _ :: _, [] => false

theorem sameL_eq : ∀ {l : List Num} {m : Ints}, sameL l m = true → l = m.map cellOfInts
  | [], [], _ => rfl
  | [], _ :: _, h => (Bool.false_ne_true h).elim
  | _ :: _, [], h => (Bool.false_ne_true h).elim
  | a :: l, p :: m, h => by
    simp only [sameL,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨lo,hi,ok⟩,t⟩ := h
    obtain ⟨⟨x,y,b⟩⟩ := a
    dsimp only at lo hi ok
    rw [List.map_cons,sameL_eq t,cellOfInts,lo,hi,ok]

def same (a : Ser 19 Num) (l : Ints) : Bool := sameL a.list l

theorem same_eq {a : Ser 19 Num} {l : Ints} (h : same a l = true) : a = lit l :=
  congrArg Ser.mk (sameL_eq h)

/-! ## 2. Six entries -/

def litV (L : Vec Ints) : Vec (Ser 19 Num) := ⟨lit L.empty,lit L.single,lit L.val,lit L.l,lit L.tree,lit L.ll⟩

def sameV (V : Vec (Ser 19 Num)) (L : Vec Ints) : Bool :=
  same V.empty L.empty && (same V.single L.single && (same V.val L.val && (same V.l L.l && (same V.tree L.tree &&
    same V.ll L.ll))))

theorem sameV_eq {V : Vec (Ser 19 Num)} {L : Vec Ints} (h : sameV V L = true) : V = litV L := by
  simp only [sameV,Bool.and_eq_true] at h
  obtain ⟨a,b,c,d,e,f⟩ := h
  exact Vec.ext (same_eq a) (same_eq b) (same_eq c) (same_eq d) (same_eq e) (same_eq f)

/-! ## 3. The red functional and the shapes of a frame -/

def litR (r : Red Ints) : Red (Ser 19 Num) := ⟨lit r.dl,lit r.dt,lit r.dll,lit r.cs,lit r.div⟩
def litS (s : Shapes Ints) : Shapes (Ser 19 Num) := ⟨litV s.pure,litV s.leaf,litV s.one,litV s.twig,litV s.two⟩

/-- A frame with another red functional and other shapes. -/
def swapF (F : Frame (Ser 19 Num)) (r : Red (Ser 19 Num)) (s : Shapes (Ser 19 Num)) : Frame (Ser 19 Num) :=
  ⟨F.K,F.t,F.u,F.base,r,s,F.put⟩

def sameF (F : Frame (Ser 19 Num)) (r : Red Ints) (s : Shapes Ints) : Bool :=
  (same F.red.dl r.dl && (same F.red.dt r.dt && (same F.red.dll r.dll && (same F.red.cs r.cs &&
    same F.red.div r.div)))) && (sameV F.shapes.pure s.pure && (sameV F.shapes.leaf s.leaf &&
      (sameV F.shapes.one s.one && (sameV F.shapes.twig s.twig && sameV F.shapes.two s.two))))

theorem sameF_eq {F : Frame (Ser 19 Num)} {r : Red Ints} {s : Shapes Ints} (h : sameF F r s = true) :
    F = swapF F (litR r) (litS s) := by
  simp only [sameF,Bool.and_eq_true] at h
  obtain ⟨⟨a,b,c,d,e⟩,p,l,o,t,w⟩ := h
  obtain ⟨K,t',u,base,⟨r₀,r₁,r₂,r₃,r₄⟩,⟨s₀,s₁,s₂,s₃,s₄⟩,put⟩ := F
  dsimp only at a b c d e p l o t w
  rw [same_eq a,same_eq b,same_eq c,same_eq d,same_eq e,sameV_eq p,sameV_eq l,sameV_eq o,sameV_eq t,sameV_eq w]
  rfl

/-! ## 4. The columns, with the solution as an argument -/

/-- The parent without its known vector, from the solution `W` and the prices `L` of the last roots. -/
def upW (W L : Vec (Ser 19 Num)) (x : Ser 19 Num) : Vec (Ser 19 Num) :=
  upOf flatF.K flatF.t W ((W.restore flatF.K.y flatF.t x).cat L)

theorem upN_eq {S : Vec (Ser 19 Num)} {x : Ser 19 Num} {W L : Vec (Ser 19 Num)}
    (h : (blockOf flatZ none).solve flatZ.K S x = W) (e : lastOf flatZ.K flatZ.plain flatZ.shapes = L) :
    upN flatZ S x = upW W L x := by
  rw [upN,h,e]
  rfl

theorem topOf_eq {S W : Vec (Ser 19 Num)} {r : Red (Ser 19 Num)}
    (h : (blockOf flatZ none).solve flatZ.K S 0 = W) (e : flatZ.red = r) : topOf flatZ none S = r.J W := by
  rw [topOf,h,e]

theorem divisor_eq {W : Vec (Ser 19 Num)} {r : Red (Ser 19 Num)}
    (h : (blockOf flatZ none).solve flatZ.K Vec.zero 1 = W) (e : flatZ.red = r) :
    (blockOf flatZ none).divisor flatZ.K flatZ.red = r.div-r.J W := by
  rw [Block.divisor,h,e]

section Columns
variable (T : Ser 19 Num) (U : Vec (Ser 19 Num)) (k : Blk)

def read0 : Bool :=
  covers 19 19 T.co k.top.empty && (covers 19 19 U.empty.co k.a00 && (covers 19 19 U.single.co k.a10 &&
    (covers 19 19 U.l.co k.a30 && (covers 19 19 U.tree.co k.a40 && covers 19 19 U.ll.co k.a50))))
def read1 : Bool :=
  covers 19 19 T.co k.top.single && (covers 19 19 U.single.co k.a11 && covers 19 19 U.ll.co k.a51)
def read2 : Bool := covers 19 19 T.co k.top.val && covers 19 19 U.val.co k.a22
def read3 : Bool :=
  covers 19 19 T.co k.top.l && (covers 19 19 U.l.co k.a33 && (covers 19 19 U.tree.co k.a43 &&
    covers 19 19 U.ll.co k.a53))
def read4 : Bool := covers 19 19 T.co k.top.tree && covers 19 19 U.tree.co k.a44
def read5 : Bool := covers 19 19 T.co k.top.ll && covers 19 19 U.ll.co k.a55
/-- Here `T` is the divisor. -/
def read6 : Bool :=
  (covers 19 19 U.val.co k.v2 && (covers 19 19 U.l.co k.v3 && (covers 19 19 U.tree.co k.v4 &&
    covers 19 19 U.ll.co k.v5))) &&
      (safeB (T.co 1) && covers 19 18 (zeroDiv (⟨[0,1]⟩ : Ser 19 Num) T).co k.inv)
end Columns

theorem col0_eq (k : Blk) : col0 19 flatZ k = read0 (topOf flatZ none (unitN 0)) (upN flatZ (unitN 0) 0) k := rfl
theorem col1_eq (k : Blk) : col1 19 flatZ k = read1 (topOf flatZ none (unitN 1)) (upN flatZ (unitN 1) 0) k := rfl
theorem col2_eq (k : Blk) : col2 19 flatZ k = read2 (topOf flatZ none (unitN 2)) (upN flatZ (unitN 2) 0) k := rfl
theorem col3_eq (k : Blk) : col3 19 flatZ k = read3 (topOf flatZ none (unitN 3)) (upN flatZ (unitN 3) 0) k := rfl
theorem col4_eq (k : Blk) : col4 19 flatZ k = read4 (topOf flatZ none (unitN 4)) (upN flatZ (unitN 4) 0) k := rfl
theorem col5_eq (k : Blk) : col5 19 flatZ k = read5 (topOf flatZ none (unitN 5)) (upN flatZ (unitN 5) 0) k := rfl
theorem value_eq (k : Blk) : valueOk 19 flatZ k =
    read6 ((blockOf flatZ none).divisor flatZ.K flatZ.red) (upN flatZ Vec.zero 1) k := rfl

end
end Domino.Motif.Eight.Arith.Pack
