import Growth1324.Upper.Check.Contours.Tiers.FeatureTables

/-! Arithmetic reads fixed-size vectors. Both nearest sums use the same
signed coordinate selected by `D.pick`. The upward sum ranges over all 26 fields. -/
namespace Hoist
open Contour Folded.Order Folded.Order.Arithmetic Assembly

variable {n : ℕ} (e : Site ≃ Fin n) (B : Book) (T : Tree) (D : Tier n)
  (v : Features n) (M : Matrix D)

def signed (i : Fin n) (j : Fin 26) : ℤ := (feature v i j : ℤ) - 2^42

def dots (l : Fin D.m) (i : Fin n) (r : Fin 8) : ℤ × ℤ :=
  ∑ j : Fin D.k,
    let f := signed v i (D.pick j)
    let z := M.rounded.get (finProdFinEquiv (l,finProdFinEquiv (r,j)))
    (f * z.1, f * z.2)

def upper (i : Fin n) (r : Fin 8) : ℤ := ∑ j, signed v i j * D.c r j

def nearRow (k : Lane D.r D.k) (l : Fin D.m) (i : Fin n) (r : Fin 8) (z : ℤ × ℤ) : Bool :=
  readOK (D.R k (r,i)) 60 z.1 &&
    boundaryOK (D.S k (r,i)) z.2 (digit D.pack (D.word i) (index D.pack l.val r)) (D.X (r,i) k)

def nearest (k : Lane D.r D.k) : Bool :=
  let l := D.idx.symm k
  Fused.startOK D.pack e B l.val .nearest (fun z => result (D.R k z) 60) &&
    decide (∀ i r, nearRow D k l i r (dots D v M l i r) = true)

def upwardCore : Bool :=
  Fused.startOK D.pack e B (2*D.m) .up (fun z => amount D.t (D.rows z)) &&
    decide (∀ i a, rowOK D.idx D.pack D.t D.w (upper D v i a)
      (digit D.pack (D.word i) (index D.pack (2*D.m) a)) (D.X (a,i)) (D.rows (a,i)) = true)

def packed : Bool :=
  decide (Fused.rootOK D.pack = true ∧ positiveOK D.a D.dual = true ∧
    Fintype.card (Fin D.r) + 8 * Fintype.card (Fin D.k) ≤ 174 ∧
    (∀ k, nearest e B D v M k = true) ∧
    (∀ i, placement D.idx D.pack (fun k => D.S k i) (D.rows i) = true) ∧
    upwardCore e B D v = true ∧ Fused.walkCheck e D.word D.pack T (next8 D.pack)
      (Fused.stateWith e B D (Fused.limit D.pack.a (D.pack.w*7))
        (Fused.highMask D.pack.a (D.pack.w*7))) = true)

variable (hv : feature v = literal e (Function.Embedding.refl _) B) (hm : Exact D M)

include hv hm in
theorem dots_eq (k : Lane D.r D.k) (i : Fin n) (r : Fin 8) :
    dots D v M (D.idx.symm k) i r =
      (rawClose e D.pick B D.A (original D) (30+D.z) k (fun j => (r,j)) i,
       rawDirect e D.pick B D.A (original D) (30+D.z) k (fun j => (r,j)) i) := by
  change (∑ j, (signed v i (D.pick j) * (entry D M k (r,j)).1,
    signed v i (D.pick j) * (entry D M k (r,j)).2)) = _
  simp only [signed,hv,hm.2,rawClose,rawDirect,corrected,prod_mk_sum,literal,
    Function.Embedding.refl_apply]

include hv in
theorem upper_eq (i : Fin n) (r : Fin 8) :
    upper D v i r = numerator e B (D.c r) i := by
  simp only [upper,signed,hv,numerator,corrected]

include hv hm in
theorem nearest_iff (k : Lane D.r D.k) :
    nearest e B D v M k = true ↔ Fused.laneCore e B D k = true := by
  simp only [nearest,Fused.laneCore,nearRow,Bool.and_eq_true,decide_eq_true_eq,
    dots_eq e B D v M hv hm,original]

include hv in
theorem upward_iff :
    upwardCore e B D v = true ↔ Fused.upCore e B D = true := by
  simp only [upwardCore,Fused.upCore,Bool.and_eq_true,decide_eq_true_eq,upper_eq e B D v hv]

include hv hm in
theorem packed_iff :
    packed e B T D v M = true ↔ Fused.packed e B T D = true := by
  simp only [packed,Fused.packed,decide_eq_true_eq,nearest_iff e B D v M hv hm,
    upward_iff e B D v hv]

theorem rounded (k : Lane D.r D.k) (i : Fin n) (r : Fin 8)
    (ok : nearest e B D v M k = true) :
    let l := D.idx.symm k
    let z := dots D v M l i r
    result (D.R k (r,i)) 60 = Packed.rd 60 .nearest z.1 ∧
    D.X (r,i) k = Folded.Error.combine (digit D.pack (D.word i) (index D.pack l.val r))
      (Packed.rd 60 .nearest z.2) := by
  simp only [nearest,Bool.and_eq_true,decide_eq_true_eq] at ok
  have a := ok.2 i r
  rw [nearRow,Bool.and_eq_true] at a
  exact ⟨read_ok a.1,joint a.2⟩

theorem ceiling (i : Fin n) (r : Fin 8) (ok : upwardCore e B D v = true) :
    amount D.t (D.rows (r,i)) = Packed.rd D.t .up (upper D v i r) ∧
    result (D.rows (r,i)).returned 30 = Packed.rd 30 .up
      (scaledToken (digit D.pack (D.word i) (index D.pack (2*D.m) r))) := by
  simp only [upwardCore,Bool.and_eq_true,decide_eq_true_eq] at ok
  have a := ok.2 i r
  rw [rowOK,Bool.and_eq_true,Bool.and_eq_true] at a
  exact ⟨upward a.1.1,upward a.1.2⟩

end Hoist
