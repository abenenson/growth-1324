import Growth1324.Upper.Check.SiteWalk.Depth

/-! Fuse the selected sum placement and the square field with the physical
nearest lane. Only whole-row operations remain in the upward pass. -/
namespace BoundaryParts
open Contour Folded.Order Folded.Order.Arithmetic Assembly Signed

variable {n : ℕ} (e : Site ≃ Fin n) (B : Book) (D : Tier n)
  (v : Hoist.Features n) (M : Hoist.Matrix D)

def starts (l : Fin D.m) : Bool :=
  Fused.startOK D.pack e B l.val .nearest (fun z => result (D.R (D.idx l) z) 60)

def header : Bool :=
  decide (Fused.rootOK D.pack = true ∧ positiveOK D.a D.dual = true ∧
    Fintype.card (Fin D.r) + 8 * Fintype.card (Fin D.k) ≤ 174 ∧
    (∀ l, starts e B D l = true) ∧
    Fused.startOK D.pack e B (2*D.m) .up (fun z => amount D.t (D.rows z)) = true ∧
    (n = 0 ∨ (2*D.m < D.pack.w ∧ squareRoom (30+D.pack.a) D.m D.w = true)))

def position (m a w j : ℕ) (s : Slice) (b : Square) : Bool :=
  decide (s.lane = j ∧ s.stride = 30+a ∧ s.count = w ∧ s.input = b.input ∧
    s.fields (2*m-1-j) = b.fields j)

def field (limit j : ℕ) (x : ℤ) (b : Square) : Bool :=
  let y := b.fields j
  decide (y = x ∧ y.natAbs < limit)

def placeAt (z : Reserve n) (l : Fin D.m) : Bool :=
  position D.m D.pack.a D.pack.w l.val (D.S (D.idx l) z).sumWord (D.rows z).block

def fieldAt (z : Reserve n) (l : Fin D.m) : Bool :=
  field (2^D.w) l.val (D.X z (D.idx l)) (D.rows z).block

def nearAt (z : Reserve n) (l : Fin D.m) : Bool :=
  Hoist.nearRow D (D.idx l) l z.2 z.1 (Hoist.dots D v M l z.2 z.1)

/-- Name shared inputs explicitly so there is one physical lookup per tuple. -/
def withLimit (limit : ℕ) (z : Reserve n) (l : Fin D.m) : Bool :=
  let k := D.idx l
  let s := D.S k z
  let x := D.X z k
  let b := (D.rows z).block
  let p := Hoist.dots D v M l z.2 z.1
  (readOK (D.R k z) 60 p.1 &&
    boundaryOK s p.2 (digit D.pack (D.word z.2) (index D.pack l.val z.1)) x) &&
    (position D.m D.pack.a D.pack.w l.val s.sumWord b && field limit l.val x b)

def combined := withLimit D v M (2^D.w)

theorem combined_iff (z : Reserve n) (l : Fin D.m) :
    combined D v M z l = true ↔ nearAt D v M z l = true ∧
      placeAt D z l = true ∧ fieldAt D z l = true := by
  unfold combined withLimit
  dsimp only
  rw [Bool.and_eq_true, Bool.and_eq_true (a := position ..)]
  rfl

structure Pattern where
  tags : List ℕ
  high : ℤ
  offsets : ℤ

def pattern : Pattern :=
  let s := 30+D.pack.a
  ⟨reflected D.m, Packed.base (s*(2*D.m)),
    Packed.pack s (2*D.m+2*D.m-1) (fun _ => Packed.base (s-1))⟩

def whole (s m : ℕ) (p : Pattern) (b : Square) : Bool :=
  decide (b.tags = p.tags ∧
    b.input = Packed.pack s (2*m) (Packed.mirror m b.fields) + p.high * b.high ∧
    (b.offsets : ℤ) = p.offsets)

theorem whole_iff (s m : ℕ) (p : Pattern) (b : Square) :
    whole s m p b = true ↔ b.tags = p.tags ∧
      b.input = Packed.pack s (2*m) (Packed.mirror m b.fields) + p.high * b.high ∧
      (b.offsets : ℤ) = p.offsets := by
  simp only [whole,decide_eq_true_eq]

def upAt (p : Pattern) (z : Reserve n) : Bool :=
  let r := D.rows z
  let u := digit D.pack (D.word z.2) (index D.pack (2*D.m) z.1)
  let s := 30+D.pack.a
  (upOK r.value D.t (Hoist.upper D v z.2 z.1) && upOK r.returned 30 (scaledToken u)) &&
    (whole s D.m p r.block && compareSquare r.block s D.m (net (amount D.t r) r.returned))

theorem placement_iff (z : Reserve n) :
    placement D.idx D.pack (fun k => D.S k z) (D.rows z) = true ↔
      2*D.m < D.pack.w ∧ ∀ l, placeAt D z l = true := by
  simp only [placement,placeAt,position,decide_eq_true_eq]

theorem row_iff (z : Reserve n) :
    rowOK D.idx D.pack D.t D.w (Hoist.upper D v z.2 z.1)
      (digit D.pack (D.word z.2) (index D.pack (2*D.m) z.1)) (D.X z) (D.rows z) = true ↔
      squareRoom (30+D.pack.a) D.m D.w = true ∧ (∀ l, fieldAt D z l = true) ∧
      upAt D v (pattern D) z = true := by
  simp only [rowOK,squareOK,layoutOK,upAt,whole_iff,pattern,fieldAt,field,
    Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨u,⟨room,tags,fields,rest⟩,sq⟩
    exact ⟨room,fields,u,⟨tags,rest⟩,sq⟩
  rintro ⟨room,fields,u,⟨tags,rest⟩,sq⟩
  exact ⟨u,⟨room,tags,fields,rest⟩,sq⟩

theorem local_iff :
    TierWalk.localChecks e B D v M = true ↔ header e B D = true ∧
      (∀ z l, combined D v M z l = true) ∧ ∀ z, upAt D v (pattern D) z = true := by
  simp only [TierWalk.localChecks,header,decide_eq_true_eq,Hoist.nearest,Hoist.upwardCore,
    Bool.and_eq_true,placement_iff,combined_iff]
  constructor
  · rintro ⟨root,pos,dim,near,place,up,rows⟩
    have h (l : Fin D.m) : starts e B D l = true ∧
        ∀ z, nearAt D v M z l = true := by
      have a := near (D.idx l)
      rw [Equiv.symm_apply_apply] at a
      exact ⟨a.1,fun z => a.2 z.2 z.1⟩
    have b (z : Reserve n) := (row_iff D v z).mp (rows z.2 z.1)
    refine ⟨⟨root,pos,dim,fun l => (h l).1,up,?_⟩,
      fun z l => ⟨(h l).2 z,(place z).2 l,(b z).2.1 l⟩,fun z => (b z).2.2⟩
    by_cases hn : n = 0
    · exact .inl hn
    let z : Reserve n := (0,⟨0,Nat.pos_of_ne_zero hn⟩)
    exact .inr ⟨(place z).1,(b z).1⟩
  rintro ⟨⟨root,pos,dim,startsOK,up,room⟩,cells,rows⟩
  have b (z : Reserve n) := room.resolve_left (Nat.ne_of_gt
    (lt_of_le_of_lt (Nat.zero_le _) z.2.isLt))
  refine ⟨root,pos,dim,?_,fun z => ⟨(b z).1,fun l => (cells z l).2.1⟩,up,?_⟩
  · intro k
    obtain ⟨l,rfl⟩ := D.idx.surjective k
    rw [Equiv.symm_apply_apply]
    exact ⟨startsOK l,fun i r => (cells (r,i) l).1⟩
  intro i r
  exact (row_iff D v (r,i)).mpr ⟨(b (r,i)).2,fun l => (cells (r,i) l).2.2,rows (r,i)⟩

end BoundaryParts
