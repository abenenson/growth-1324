module

public import Growth1324.Lower.Analytic.Slope.Packed.Cells.OtherSites

/-! # Comparison of series of cells in stages

The comparison proceeds in stages. Each stage compares the computed series with
the supplied cells, requiring equal endpoints and two valid flags. A Boolean
says that they EQUAL the values of the interval formulas, and equal values are replaced. No bound changes. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack.Stage
open Det
noncomputable section

/-! ## 1. Equality -/

def sameN (a b : Num) : Bool :=
  decide (a.cell.lo = b.cell.lo) && (decide (a.cell.hi = b.cell.hi) && (a.cell.ok && b.cell.ok))

theorem sameN_eq {a b : Num} (h : sameN a b = true) : a = b := by
  simp only [sameN,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨l,u,p,q⟩ := h
  rcases a with ⟨⟨a₁,a₂,a₃⟩⟩
  rcases b with ⟨⟨b₁,b₂,b₃⟩⟩
  change a₁ = b₁ at l
  change a₂ = b₂ at u
  change a₃ = true at p
  change b₃ = true at q
  rw [l,u,p,q]

def sameL : List Num → List Num → Bool
  | [], [] => true
  | a :: l, b :: k => sameN a b && sameL l k
  | _, _ => false

theorem sameL_eq : ∀ {l k : List Num}, sameL l k = true → l = k
  | [], [], _ => rfl
  | a :: l, b :: k, h => by
    simp only [sameL,Bool.and_eq_true] at h
    rw [sameN_eq h.1,sameL_eq h.2]
  | [], _ :: _, h => (Bool.false_ne_true h).elim
  | _ :: _, [], h => (Bool.false_ne_true h).elim

section Length
variable {n : ℕ}

def sameS (a b : Ser n Num) : Bool := sameL a.list b.list

theorem sameS_eq {a b : Ser n Num} (h : sameS a b = true) : a = b := by
  cases a
  cases b
  exact congrArg Ser.mk (sameL_eq h)

def sameC (a b : Vec (Ser n Num)) : Bool :=
  sameS a.empty b.empty && (sameS a.single b.single && (sameS a.val b.val && (sameS a.l b.l &&
    (sameS a.tree b.tree && sameS a.ll b.ll))))

theorem sameC_eq {a b : Vec (Ser n Num)} (h : sameC a b = true) : a = b := by
  simp only [sameC,Bool.and_eq_true] at h
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := h
  exact Vec.ext (sameS_eq h₀) (sameS_eq h₁) (sameS_eq h₂) (sameS_eq h₃) (sameS_eq h₄) (sameS_eq h₅)

def sameShapes (a b : Shapes (Ser n Num)) : Bool :=
  sameC a.pure b.pure && (sameC a.leaf b.leaf && (sameC a.one b.one && (sameC a.twig b.twig && sameC a.two b.two)))

theorem sameShapes_eq {a b : Shapes (Ser n Num)} (h : sameShapes a b = true) : a = b := by
  simp only [sameShapes,Bool.and_eq_true] at h
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := h
  cases a
  cases b
  rw [Shapes.mk.injEq]
  exact ⟨sameC_eq h₀,sameC_eq h₁,sameC_eq h₂,sameC_eq h₃,sameC_eq h₄⟩

def sameRed (a b : Red (Ser n Num)) : Bool :=
  sameS a.dl b.dl && (sameS a.dt b.dt && (sameS a.dll b.dll && (sameS a.cs b.cs && sameS a.div b.div)))

theorem sameRed_eq {a b : Red (Ser n Num)} (h : sameRed a b = true) : a = b := by
  simp only [sameRed,Bool.and_eq_true] at h
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := h
  cases a
  cases b
  rw [Red.mk.injEq]
  exact ⟨sameS_eq h₀,sameS_eq h₁,sameS_eq h₂,sameS_eq h₃,sameS_eq h₄⟩

def sameLoc (a b : Local Num) : Bool :=
  sameN a.j b.j && (sameN a.e b.e && (sameN a.h b.h && (sameN a.b b.b && (sameN a.a b.a && (sameN a.i b.i &&
    sameN a.o b.o)))))

theorem sameLoc_eq {a b : Local Num} (h : sameLoc a b = true) : a = b := by
  simp only [sameLoc,Bool.and_eq_true] at h
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  cases a
  cases b
  rw [Local.mk.injEq]
  exact ⟨sameN_eq h₀,sameN_eq h₁,sameN_eq h₂,sameN_eq h₃,sameN_eq h₄,sameN_eq h₅,sameN_eq h₆⟩

/-! ## 2. The entries of a kit from the written shapes -/

variable {F : Frame (Ser n Num)} {S : Shapes (Ser n Num)}

theorem last_of (h : F.shapes = S) (w : Local Num) : F.last w = lastOf F.K (F.put w) S := by
  subst h
  rfl

theorem whole_of (h : F.shapes = S) (w : Local Num) : F.whole w = wholeOf F.K (F.put w) S := by
  subst h
  rfl

def lastLit (F : Frame (Ser n Num)) (S : Shapes (Ser n Num)) (z : Kit) (f : Four) : Bool :=
  entryOk n (lastOf F.K (F.put (lastCells f)) S) (deadLast f) (look f z.last)
def wholeLit (F : Frame (Ser n Num)) (S : Shapes (Ser n Num)) (z : Kit) (f : Four) : Bool :=
  entryOk n ((wholeOf F.K (F.put (wholeCells f)) S).scale F.t) (deadWhole f) (look f z.whole)

theorem lastAt_of {z : Kit} {f : Four} (h : sameShapes F.shapes S = true) (g : lastLit F S z f = true) :
    lastAt F z f = true := by
  rw [lastAt,last_of (sameShapes_eq h)]
  exact g

theorem wholeAt_of {z : Kit} {f : Four} (h : sameShapes F.shapes S = true) (g : wholeLit F S z f = true) :
    wholeAt F z f = true := by
  rw [wholeAt,whole_of (sameShapes_eq h)]
  exact g

/-! ## 3. The full vectors in stages -/

/-- `completeOf` with its three shared quotients as arguments. -/
def restOf {α : Type} [Ops α] (K : Coef α) (t e v : α) (Z C : Vec α) (q j l : α) : Vec α :=
  ⟨e,solveAOf K t e q Z.empty (t*e) (t*(e*Z.single+C.single))-t*e,1+t*(v*simpleOf K t v Z.val C.val),l-t*v,
    solveAOf K t v q Z.empty (t*K.y*l) (t*(v*Z.tree+C.tree))-t*K.y*l,
    solveAOf K t v q Z.empty (t*l*j+t*l) (t*(l*(K.x*j+Z.single)+v*Z.ll+C.ll))-t*l⟩

theorem complete_of {α : Type} [Ops α] {K : Coef α} {t e v : α} {Z C : Vec α} {q j l : α}
    (hq : simpleOf K t e Z.empty C.empty = q)
    (hj : solveQOf K t e q Z.empty (t*e) (t*(e*Z.single+C.single)) = j)
    (hl : solveAOf K t v q Z.empty (t*v) (t*(v*Z.l+C.l)) = l) :
    completeOf K t e v Z C = restOf K t e v Z C q j l := by
  subst hq
  subst hj
  subst hl
  rfl

theorem full_of {α : Type} [Ops α] {K : Coef α} {t e v : α} {Z C W R : Vec α} (hW : completeOf K t e v Z C = W)
    (hR : W.restore K.y t v = R) :
    fullOf K t e v Z C = (W.scale K.x).plus (startOf (1-K.x) t ((R.cat Z).plus C)) := by
  subst hW
  subst hR
  rfl

/-- The three shared quotients. -/
def quotOk (F : Frame (Ser n Num)) (v : Ser n Num) (Z C : Vec (Ser n Num)) (q j l : Ser n Num) : Bool :=
  sameS (simpleOf F.K F.t F.u Z.empty C.empty) q &&
    (sameS (solveQOf F.K F.t F.u q Z.empty (F.t*F.u) (F.t*(F.u*Z.single+C.single))) j &&
      sameS (solveAOf F.K F.t v q Z.empty (F.t*v) (F.t*(v*Z.l+C.l))) l)

/-- The full state, its product with the size, and the full parent, from the completed vector `W`. -/
def fullOk (F : Frame (Ser n Num)) (v : Ser n Num) (Z C W R T Q : Vec (Ser n Num)) : Bool :=
  sameC (W.restore F.K.y F.t v) R && (sameC (R.scale F.t) T &&
    sameC ((W.scale F.K.x).plus (startOf (1-F.K.x) F.t ((R.cat Z).plus C))) Q)

theorem full_lit {v : Ser n Num} {Z C W R T Q : Vec (Ser n Num)} {q j l : Ser n Num}
    (z : F.last plainC = Z) (c : F.whole plainC = C) (h₁ : quotOk F v Z C q j l = true)
    (hW : sameC (restOf F.K F.t F.u v Z C q j l) W = true) (h₂ : fullOk F v Z C W R T Q = true) :
    (F.fullA v).scale F.t = T ∧ F.fullQ v = Q := by
  simp only [quotOk,Bool.and_eq_true] at h₁
  simp only [fullOk,Bool.and_eq_true] at h₂
  obtain ⟨hq,hj,hl⟩ := h₁
  obtain ⟨hR,hT,hQ⟩ := h₂
  have w : completeOf F.K F.t F.u v Z C = W :=
    (complete_of (sameS_eq hq) (sameS_eq hj) (sameS_eq hl)).trans (sameC_eq hW)
  have r := sameC_eq hR
  constructor
  · rw [Frame.fullA,z,c,w,r]
    exact sameC_eq hT
  rw [Frame.fullQ,z,c,full_of w r]
  exact sameC_eq hQ

/-- `nilOk` with written inputs at the first site. -/
def nilLit {l : ℕ} (T Q L : Vec (Ser n Num)) (G : Frame (Ser l Num)) (w : Ser l Num) (E : Env) : Bool :=
  useV (roundV n T) fun a ↦ useV (roundV n Q) fun q ↦ useV (roundV n L) fun e ↦
    useV (roundV l ((G.fullA w).scale G.t)) fun a' ↦ useV (roundV l (G.fullQ w)) fun q' ↦
      useV (roundV l (G.last (lastCells (gateFour 0)))) fun e' ↦
        (coversV n n T a && (coversV n n Q q && coversV n n L e)) &&
          ((coversV l l ((G.fullA w).scale G.t) a' && (coversV l l (G.fullQ w) q' &&
            coversV l l (G.last (lastCells (gateFour 0))) e')) &&
              nilRun E ⟨e,zeroV,e',zeroV⟩ ⟨a,zeroV,a',zeroV⟩ 0 ⟨q,zeroV,q',zeroV⟩ E.nils)

theorem nilOk_of {l : ℕ} {u : Ser n Num} {T Q L : Vec (Ser n Num)} {G : Frame (Ser l Num)} {w : Ser l Num} {E : Env}
    (h : (F.fullA u).scale F.t = T ∧ F.fullQ u = Q) (hL : F.last (lastCells (gateFour 0)) = L)
    (g : nilLit T Q L G w E = true) : nilOk F u G w E = true := by
  rw [nilOk,h.1,h.2,hL]
  exact g
end Length

end
end Domino.Motif.Eight.Arith.Pack.Stage
