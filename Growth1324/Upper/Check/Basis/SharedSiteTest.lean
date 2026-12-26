import Growth1324.Upper.Check.Basis.ReserveTest
import Growth1324.Upper.Check.Walks.Walk

/-! All extra-column inequalities at one site, with every feature row and basis row bound once.

`ExtraZ.siteOK` reads `Y` again for each reserve, column and step. If `Y` is the product of `R` with
the features, the eleven steps give one weighted feature row each. The weights do not depend on the
reserve or on the column. From the first saturated step on the reserve stays 7, so the sums of these
rows from step 0 to 7 onward are enough. The evaluator works on naturals. A basis entry is stored
with bias 2^63, and only the coordinates 0 and 20 to 25 occur. -/
namespace ExtraShare
open ExactGap ExtraWalk Contour PayWalk FreeRound

/-- The coordinates 0 and 20 to 25. -/
structure Row where
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  c4 : ℕ
  c5 : ℕ
  c6 : ℕ

namespace Row
variable (x y : Row)

def dot : ℕ :=
  Nat.add (Nat.mul x.c0 y.c0) (Nat.add (Nat.mul x.c1 y.c1) (Nat.add (Nat.mul x.c2 y.c2)
    (Nat.add (Nat.mul x.c3 y.c3) (Nat.add (Nat.mul x.c4 y.c4) (Nat.add (Nat.mul x.c5 y.c5)
      (Nat.mul x.c6 y.c6))))))

def mass : ℕ := Nat.add x.c0 (Nat.add x.c1 (Nat.add x.c2 (Nat.add x.c3 (Nat.add x.c4
  (Nat.add x.c5 x.c6)))))

def scale (a : ℕ) : Row := ⟨Nat.mul a x.c0,Nat.mul a x.c1,Nat.mul a x.c2,Nat.mul a x.c3,
  Nat.mul a x.c4,Nat.mul a x.c5,Nat.mul a x.c6⟩

def plus : Row := ⟨Nat.add x.c0 y.c0,Nat.add x.c1 y.c1,Nat.add x.c2 y.c2,Nat.add x.c3 y.c3,
  Nat.add x.c4 y.c4,Nat.add x.c5 y.c5,Nat.add x.c6 y.c6⟩

/-- Remove the feature bias 2^42. -/
def lift : Row := ⟨Nat.sub x.c0 4398046511104,Nat.sub x.c1 4398046511104,
  Nat.sub x.c2 4398046511104,Nat.sub x.c3 4398046511104,Nat.sub x.c4 4398046511104,
  Nat.sub x.c5 4398046511104,Nat.sub x.c6 4398046511104⟩

/-- No feature in use is negative, so `lift` loses nothing. -/
def over : Bool :=
  Nat.ble 4398046511104 x.c0 && (Nat.ble 4398046511104 x.c1 && (Nat.ble 4398046511104 x.c2 &&
    (Nat.ble 4398046511104 x.c3 && (Nat.ble 4398046511104 x.c4 && (Nat.ble 4398046511104 x.c5 &&
      Nat.ble 4398046511104 x.c6)))))

def get : ℕ → ℕ
  | 0 => x.c0
  | 1 => x.c1
  | 2 => x.c2
  | 3 => x.c3
  | 4 => x.c4
  | 5 => x.c5
  | _ => x.c6

theorem dot_scale (a : ℕ) : x.dot (y.scale a) = a * x.dot y := by
  simp only [dot,scale,Nat.add_eq,Nat.mul_eq]
  ring

theorem dot_plus (z : Row) : x.dot (y.plus z) = x.dot y + x.dot z := by
  simp only [dot,plus,Nat.add_eq,Nat.mul_eq]
  ring

theorem mass_scale (a : ℕ) : (x.scale a).mass = a * x.mass := by
  simp only [mass,scale,Nat.add_eq,Nat.mul_eq]
  ring

theorem mass_plus : (x.plus y).mass = x.mass + y.mass := by
  simp only [mass,plus,Nat.add_eq]
  ring

end Row

/-- `x` stores the seven coordinates of `v`, raised by `b`. -/
def Holds (x : Row) (b : ℤ) (v : Vec) : Prop :=
  (x.c0 : ℤ) = v 0 + b ∧ (x.c1 : ℤ) = v 20 + b ∧ (x.c2 : ℤ) = v 21 + b ∧
    (x.c3 : ℤ) = v 22 + b ∧ (x.c4 : ℤ) = v 23 + b ∧ (x.c5 : ℤ) = v 24 + b ∧ (x.c6 : ℤ) = v 25 + b

def Sparse (v : Vec) : Prop := ∀ c : Fin 26, c.val ≠ 0 → c.val < 20 → v c = 0

theorem live {v φ : Vec} (h : Sparse v) : FreeRound.dot v φ = v 0 * φ 0 + (v 20 * φ 20 +
    (v 21 * φ 21 + (v 22 * φ 22 + (v 23 * φ 23 + (v 24 * φ 24 + v 25 * φ 25))))) := by
  have out : ∀ j : Fin 26, j ∉ ({0,20,21,22,23,24,25} : Finset (Fin 26)) →
      j.val ≠ 0 ∧ j.val < 20 := by decide
  rw [FreeRound.dot,← Finset.sum_subset
    (Finset.subset_univ ({0,20,21,22,23,24,25} : Finset (Fin 26)))
    (fun j _ hj => by rw [h j (out j hj).1 (out j hj).2,zero_mul])]
  rw [Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_singleton]

theorem dot_row {x y : Row} {b : ℤ} {v φ : Vec} (hx : Holds x b v) (hy : Holds y 0 φ)
    (hv : Sparse v) : (x.dot y : ℤ) = FreeRound.dot v φ + b * y.mass := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6⟩ := hx
  obtain ⟨b0,b1,b2,b3,b4,b5,b6⟩ := hy
  rw [live hv]
  simp only [Row.dot,Row.mass,Nat.add_eq,Nat.mul_eq]
  push_cast
  rw [a0,a1,a2,a3,a4,a5,a6,b0,b1,b2,b3,b4,b5,b6]
  ring

theorem lower_one {b c : ℕ} {z : ℤ} (h : (c : ℤ) = z + b) (ok : Nat.ble b c = true) :
    ((Nat.sub c b : ℕ) : ℤ) = z + 0 := by
  rw [Nat.sub_eq,Nat.cast_sub (Nat.le_of_ble_eq_true ok),h]
  ring

/-- `lift_holds` with the bias as a variable, so that no large literal is unfolded. -/
theorem lower_holds {b : ℕ} {B : ℤ} (hb : (b : ℤ) = B) {x : Row} {φ : Vec} (h : Holds x B φ)
    (ok : (Nat.ble b x.c0 && (Nat.ble b x.c1 && (Nat.ble b x.c2 && (Nat.ble b x.c3 &&
      (Nat.ble b x.c4 && (Nat.ble b x.c5 && Nat.ble b x.c6)))))) = true) :
    Holds ⟨Nat.sub x.c0 b,Nat.sub x.c1 b,Nat.sub x.c2 b,Nat.sub x.c3 b,Nat.sub x.c4 b,
      Nat.sub x.c5 b,Nat.sub x.c6 b⟩ 0 φ := by
  subst hb
  simp only [Bool.and_eq_true] at ok
  obtain ⟨o0,o1,o2,o3,o4,o5,o6⟩ := ok
  obtain ⟨a0,a1,a2,a3,a4,a5,a6⟩ := h
  exact ⟨lower_one a0 o0,lower_one a1 o1,lower_one a2 o2,lower_one a3 o3,lower_one a4 o4,
    lower_one a5 o5,lower_one a6 o6⟩

theorem lower_get {b : ℕ} {B : ℤ} (hb : (b : ℤ) = B) (x : Row) (k : ℕ) :
    ((x.get k : ℕ) : ℤ) - B ≤
      (((⟨Nat.sub x.c0 b,Nat.sub x.c1 b,Nat.sub x.c2 b,Nat.sub x.c3 b,Nat.sub x.c4 b,
        Nat.sub x.c5 b,Nat.sub x.c6 b⟩ : Row).get k : ℕ) : ℤ) := by
  subst hb
  have h (c : ℕ) : (c : ℤ) - b ≤ ((Nat.sub c b : ℕ) : ℤ) := by
    rw [Nat.sub_eq]
    omega
  rcases k with _|_|_|_|_|_|k <;> exact h _

theorem castBias : ((4398046511104 : ℕ) : ℤ) = 2^42 := by norm_num

theorem lift_holds {x : Row} {φ : Vec} (h : Holds x (2^42) φ) (ok : x.over = true) :
    Holds x.lift 0 φ :=
  have z := lower_holds castBias h ok
  z

theorem lift_get (x : Row) (k : ℕ) : ((x.get k : ℕ) : ℤ) - 2^42 ≤ ((x.lift.get k : ℕ) : ℤ) :=
  have z := lower_get castBias x k
  z

/-- Weighted rows of one site. `g k` is step k, `t k` is the sum from step k on. Both carry the
factor Q-A. `f` is the row of the site itself times Q^11. The last three are bias corrections. -/
structure Frame where
  x : Row
  f : Row
  g0 : Row
  g1 : Row
  g2 : Row
  g3 : Row
  g4 : Row
  g5 : Row
  g6 : Row
  t0 : Row
  t1 : Row
  t2 : Row
  t3 : Row
  t4 : Row
  t5 : Row
  t6 : Row
  t7 : Row
  kf : ℕ
  k0 : ℕ
  k1 : ℕ

/-- Step t with incoming mass p and k steps still to go. 649613804 is Q-A. -/
def part (D : Fin 11 → Row) (a : Fin 11 → ℕ) (p k : ℕ) (t : Fin 11) : Row :=
  (D t).scale (Nat.mul 649613804 (Nat.mul p (Nat.mul (Nat.sub 1073741824 (a t))
    (Nat.pow 2 (Nat.mul 30 k)))))

def frame (x : Row) (D : Fin 11 → Row) (a : Fin 11 → ℕ) : Frame :=
  let p1 := a 0
  let p2 := Nat.mul p1 (a 1)
  let p3 := Nat.mul p2 (a 2)
  let p4 := Nat.mul p3 (a 3)
  let p5 := Nat.mul p4 (a 4)
  let p6 := Nat.mul p5 (a 5)
  let p7 := Nat.mul p6 (a 6)
  let p8 := Nat.mul p7 (a 7)
  let p9 := Nat.mul p8 (a 8)
  let p10 := Nat.mul p9 (a 9)
  let g0 := part D a 1 9 0
  let g1 := part D a p1 8 1
  let g2 := part D a p2 7 2
  let g3 := part D a p3 6 3
  let g4 := part D a p4 5 4
  let g5 := part D a p5 4 5
  let g6 := part D a p6 3 6
  let t10 := (D 10).scale (Nat.mul 649613804 p10)
  let t9 := (part D a p9 0 9).plus t10
  let t8 := (part D a p8 1 8).plus t9
  let t7 := (part D a p7 2 7).plus t8
  let t6 := g6.plus t7
  let t5 := g5.plus t6
  let t4 := g4.plus t5
  let t3 := g3.plus t4
  let t2 := g2.plus t3
  let t1 := g1.plus t2
  let t0 := g0.plus t1
  let f := x.scale (Nat.pow 2 (Nat.mul 30 11))
  ⟨x,f,g0,g1,g2,g3,g4,g5,g6,t0,t1,t2,t3,t4,t5,t6,t7,Nat.mul 9223372036854775808 f.mass,
    Nat.mul 9223372036854775808 t1.mass,Nat.mul 9223372036854775808 t0.mass⟩

/-- One column. `X` is feature `axis` at reserve `owner` and at most zero at the others. -/
structure Entry where
  owner : ℕ
  axis : ℕ
  r0 : Row
  r1 : Row
  r2 : Row
  r3 : Row
  r4 : Row
  r5 : Row
  r6 : Row
  r7 : Row

def Entry.row (e : Entry) : Fin 8 → Row := ![e.r0,e.r1,e.r2,e.r3,e.r4,e.r5,e.r6,e.r7]

/-- The accumulated part at reserve r. A step at reserve w reads row w-1, and 7 reads row 7. -/
def walked (s : Frame) (e : Entry) : ℕ → ℕ
  | 0 => Nat.add (e.r0.dot s.g1) (Nat.add (e.r1.dot s.g2) (Nat.add (e.r2.dot s.g3)
      (Nat.add (e.r3.dot s.g4) (Nat.add (e.r4.dot s.g5) (Nat.add (e.r5.dot s.g6)
        (e.r7.dot s.t7))))))
  | 1 => Nat.add (e.r0.dot s.g0) (Nat.add (e.r1.dot s.g1) (Nat.add (e.r2.dot s.g2)
      (Nat.add (e.r3.dot s.g3) (Nat.add (e.r4.dot s.g4) (Nat.add (e.r5.dot s.g5)
        (e.r7.dot s.t6))))))
  | 2 => Nat.add (e.r1.dot s.g0) (Nat.add (e.r2.dot s.g1) (Nat.add (e.r3.dot s.g2)
      (Nat.add (e.r4.dot s.g3) (Nat.add (e.r5.dot s.g4) (e.r7.dot s.t5)))))
  | 3 => Nat.add (e.r2.dot s.g0) (Nat.add (e.r3.dot s.g1) (Nat.add (e.r4.dot s.g2)
      (Nat.add (e.r5.dot s.g3) (e.r7.dot s.t4))))
  | 4 => Nat.add (e.r3.dot s.g0) (Nat.add (e.r4.dot s.g1) (Nat.add (e.r5.dot s.g2)
      (e.r7.dot s.t3)))
  | 5 => Nat.add (e.r4.dot s.g0) (Nat.add (e.r5.dot s.g1) (e.r7.dot s.t2))
  | 6 => Nat.add (e.r5.dot s.g0) (e.r7.dot s.t1)
  | _ => e.r7.dot s.t0

/-- One of the 384 inequalities, all terms moved to the side where they are positive. -/
def cell (s : Frame) (e : Entry) (x r : ℕ) (y : Row) (k : ℕ) : Bool :=
  Nat.ble (Nat.add (cond (Nat.beq e.owner r) x 0) (Nat.add (walked s e r) s.kf))
    (Nat.add (y.dot s.f) k)

def column (s : Frame) (e : Entry) : Bool :=
  let x := Nat.mul (Nat.mul 466333689655611883520 (Nat.pow 2 (Nat.mul 30 10))) (s.x.get e.axis)
  cell s e x 0 e.r0 s.k0 && (cell s e x 1 e.r1 s.k1 && (cell s e x 2 e.r2 s.k1 &&
    (cell s e x 3 e.r3 s.k1 && (cell s e x 4 e.r4 s.k1 && (cell s e x 5 e.r5 s.k1 &&
      (cell s e x 6 e.r6 s.k1 && cell s e x 7 e.r7 s.k1))))))

variable {n l : ℕ}

def feat (u : Fin n → Row) (w : Walk n) (t : Fin 11) : Row := (u w.cells[t.val].1).lift
def weight (w : Walk n) (t : Fin 11) : ℕ := w.cells[t.val].2.toNat

/-- The whole test of one site over `l` columns. -/
def site (u : Fin n → Row) (P : ℕ → Entry) (l : ℕ) (i : Fin n) (w : Walk n) : Bool :=
  (u i).over && ((List.finRange 11).all (fun t => (u w.cells[t.val].1).over) &&
    (List.range l).all (column (frame (u i).lift (feat u w) (weight w)) ∘ P))

/-- What the stored rows mean. `product` is what the packed basis check proves. -/
structure Source (T : BasisZ.Tables n l) (φ : Fin n → Vec) (u : Fin n → Row) (P : ℕ → Entry) :
    Prop where
  product : ∀ r j i, T.Y r j i = FreeRound.dot (T.R r j) (φ i)
  sparse : ∀ r j, Sparse (T.R r j)
  basis : ∀ r j, Holds ((P j.val).row r) (2^63) (T.R r j)
  feature : ∀ i, Holds (u i) (2^42) (φ i)
  numer : ∀ (r : Fin 8) (j : Fin l) i, T.X r j i ≤
    ((cond (Nat.beq (P j.val).owner r.val) ((u i).lift.get (P j.val).axis) 0 : ℕ) : ℤ)

end ExtraShare
