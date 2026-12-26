import Growth1324.Upper.Check.Basis.SharedSiteTest
import Growth1324.Upper.Check.Rows.Decode.Bytes

/-! The shared site test with all 48 columns in one word. Definitions only.

`ExtraShare.column` runs eight formulas for each column. They are linear in the rows of the column,
so here the same formulas run once on words that hold the 48 columns in lanes of 448 bits. Every
number that is read more than once is reduced once and handed on. The features enter before the
weights: a weighted row ends in up to 330 zero bits, and the kernel hashes a numeral by its low bits.
`fits` is the explicit width check for the lanes. -/

namespace ExtraSites
open ExtraShare PayWalk
open P9Leaf (force each field)

noncomputable section

/-! ### Rows of words -/

/-- Reduces the seven numbers of a row once. -/
def held {α : Type} (x : Row) (K : Row → α) : α :=
  force x.c0 fun c0 => force x.c1 fun c1 => force x.c2 fun c2 => force x.c3 fun c3 =>
    force x.c4 fun c4 => force x.c5 fun c5 => force x.c6 fun c6 => K ⟨c0,c1,c2,c3,c4,c5,c6⟩

/-- 48 rows in one row of words, row `j` in lane `j`. -/
def pile (ρ : ℕ → Row) : Row :=
  ⟨Decode.join 448 (fun j => (ρ j).c0) 48,Decode.join 448 (fun j => (ρ j).c1) 48,
    Decode.join 448 (fun j => (ρ j).c2) 48,Decode.join 448 (fun j => (ρ j).c3) 48,
    Decode.join 448 (fun j => (ρ j).c4) 48,Decode.join 448 (fun j => (ρ j).c5) 48,
    Decode.join 448 (fun j => (ρ j).c6) 48⟩

/-- The row whose product with `x` is `x.get k`. -/
def unit : ℕ → Row
  | 0 => ⟨1,0,0,0,0,0,0⟩
  | 1 => ⟨0,1,0,0,0,0,0⟩
  | 2 => ⟨0,0,1,0,0,0,0⟩
  | 3 => ⟨0,0,0,1,0,0,0⟩
  | 4 => ⟨0,0,0,0,1,0,0⟩
  | 5 => ⟨0,0,0,0,0,1,0⟩
  | _ => ⟨0,0,0,0,0,0,1⟩

/-- The feature that column `e` charges at reserve `r`, as a row. -/
def own (e : Entry) (r : ℕ) : Row := cond (Nat.beq e.owner r) (unit e.axis) ⟨0,0,0,0,0,0,0⟩

/-- All columns: the eight basis rows, the eight rows of charged features, a one in each lane, and
the top bit of each lane. -/
structure Wide where
  e : Entry
  o0 : Row
  o1 : Row
  o2 : Row
  o3 : Row
  o4 : Row
  o5 : Row
  o6 : Row
  o7 : Row
  one : ℕ
  top : ℕ

def ones : ℕ := Decode.join 448 (fun _ => 1) 48
def tops : ℕ := Decode.join 448 (fun _ => Nat.pow 2 447) 48

def basisOf (P : ℕ → Entry) : Entry :=
  ⟨0,0,pile fun j => (P j).r0,pile fun j => (P j).r1,pile fun j => (P j).r2,pile fun j => (P j).r3,
    pile fun j => (P j).r4,pile fun j => (P j).r5,pile fun j => (P j).r6,pile fun j => (P j).r7⟩

def wideOf (P : ℕ → Entry) : Wide :=
  ⟨basisOf P,pile fun j => own (P j) 0,pile fun j => own (P j) 1,pile fun j => own (P j) 2,
    pile fun j => own (P j) 3,pile fun j => own (P j) 4,pile fun j => own (P j) 5,
    pile fun j => own (P j) 6,pile fun j => own (P j) 7,ones,tops⟩

/-- Hands on `wideOf P` with every word reduced. -/
def widen {α : Type} (P : ℕ → Entry) (K : Wide → α) : α :=
  held (wideOf P).e.r0 fun r0 => held (wideOf P).e.r1 fun r1 => held (wideOf P).e.r2 fun r2 =>
  held (wideOf P).e.r3 fun r3 => held (wideOf P).e.r4 fun r4 => held (wideOf P).e.r5 fun r5 =>
  held (wideOf P).e.r6 fun r6 => held (wideOf P).e.r7 fun r7 =>
  held (wideOf P).o0 fun o0 => held (wideOf P).o1 fun o1 => held (wideOf P).o2 fun o2 =>
  held (wideOf P).o3 fun o3 => held (wideOf P).o4 fun o4 => held (wideOf P).o5 fun o5 =>
  held (wideOf P).o6 fun o6 => held (wideOf P).o7 fun o7 =>
  force ones fun one => force tops fun top =>
    K ⟨⟨0,0,r0,r1,r2,r3,r4,r5,r6,r7⟩,o0,o1,o2,o3,o4,o5,o6,o7,one,top⟩

/-! ### One site -/

/-- The row of the site, the rows of its eleven closes, and the coefficient of each close. -/
structure Load where
  x : Row
  d0 : Row
  d1 : Row
  d2 : Row
  d3 : Row
  d4 : Row
  d5 : Row
  d6 : Row
  d7 : Row
  d8 : Row
  d9 : Row
  d10 : Row
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  c4 : ℕ
  c5 : ℕ
  c6 : ℕ
  c7 : ℕ
  c8 : ℕ
  c9 : ℕ
  c10 : ℕ

/-- The factor of `ExtraShare.part`: incoming mass `p`, weight `a`, `k` steps still to go. -/
def close (p a k : ℕ) : ℕ :=
  Nat.mul 649613804 (Nat.mul p (Nat.mul (Nat.sub 1073741824 a) (Nat.pow 2 (Nat.mul 30 k))))

/-- Refuses a feature below the bias, then removes the bias. -/
def fetch (y : Row) (K : Row → Bool) : Bool := held y fun y => and y.over (held y.lift K)

namespace Load
variable (s : Load) (w : Row)

/-- Row `w` against the closes from step `k` on. -/
def t10 : ℕ := Nat.mul s.c10 (w.dot s.d10)
def t9 : ℕ := Nat.add (Nat.mul s.c9 (w.dot s.d9)) (s.t10 w)
def t8 : ℕ := Nat.add (Nat.mul s.c8 (w.dot s.d8)) (s.t9 w)
def t7 : ℕ := Nat.add (Nat.mul s.c7 (w.dot s.d7)) (s.t8 w)
def t6 : ℕ := Nat.add (Nat.mul s.c6 (w.dot s.d6)) (s.t7 w)
def t5 : ℕ := Nat.add (Nat.mul s.c5 (w.dot s.d5)) (s.t6 w)
def t4 : ℕ := Nat.add (Nat.mul s.c4 (w.dot s.d4)) (s.t5 w)
def t3 : ℕ := Nat.add (Nat.mul s.c3 (w.dot s.d3)) (s.t4 w)
def t2 : ℕ := Nat.add (Nat.mul s.c2 (w.dot s.d2)) (s.t3 w)
def t1 : ℕ := Nat.add (Nat.mul s.c1 (w.dot s.d1)) (s.t2 w)
def t0 : ℕ := Nat.add (Nat.mul s.c0 (w.dot s.d0)) (s.t1 w)

/-- The accumulated part at each reserve, the formulas of `ExtraShare.walked`. -/
def a0 (e : Entry) : ℕ := Nat.add (Nat.mul s.c1 (e.r0.dot s.d1)) (Nat.add (Nat.mul s.c2 (e.r1.dot s.d2))
  (Nat.add (Nat.mul s.c3 (e.r2.dot s.d3)) (Nat.add (Nat.mul s.c4 (e.r3.dot s.d4))
    (Nat.add (Nat.mul s.c5 (e.r4.dot s.d5)) (Nat.add (Nat.mul s.c6 (e.r5.dot s.d6)) (s.t7 e.r7))))))
def a1 (e : Entry) : ℕ := Nat.add (Nat.mul s.c0 (e.r0.dot s.d0)) (Nat.add (Nat.mul s.c1 (e.r1.dot s.d1))
  (Nat.add (Nat.mul s.c2 (e.r2.dot s.d2)) (Nat.add (Nat.mul s.c3 (e.r3.dot s.d3))
    (Nat.add (Nat.mul s.c4 (e.r4.dot s.d4)) (Nat.add (Nat.mul s.c5 (e.r5.dot s.d5)) (s.t6 e.r7))))))
def a2 (e : Entry) : ℕ := Nat.add (Nat.mul s.c0 (e.r1.dot s.d0)) (Nat.add (Nat.mul s.c1 (e.r2.dot s.d1))
  (Nat.add (Nat.mul s.c2 (e.r3.dot s.d2)) (Nat.add (Nat.mul s.c3 (e.r4.dot s.d3))
    (Nat.add (Nat.mul s.c4 (e.r5.dot s.d4)) (s.t5 e.r7)))))
def a3 (e : Entry) : ℕ := Nat.add (Nat.mul s.c0 (e.r2.dot s.d0)) (Nat.add (Nat.mul s.c1 (e.r3.dot s.d1))
  (Nat.add (Nat.mul s.c2 (e.r4.dot s.d2)) (Nat.add (Nat.mul s.c3 (e.r5.dot s.d3)) (s.t4 e.r7))))
def a4 (e : Entry) : ℕ := Nat.add (Nat.mul s.c0 (e.r3.dot s.d0)) (Nat.add (Nat.mul s.c1 (e.r4.dot s.d1))
  (Nat.add (Nat.mul s.c2 (e.r5.dot s.d2)) (s.t3 e.r7)))
def a5 (e : Entry) : ℕ := Nat.add (Nat.mul s.c0 (e.r4.dot s.d0)) (Nat.add (Nat.mul s.c1 (e.r5.dot s.d1))
  (s.t2 e.r7))
def a6 (e : Entry) : ℕ := Nat.add (Nat.mul s.c0 (e.r5.dot s.d0)) (s.t1 e.r7)
def a7 (e : Entry) : ℕ := s.t0 e.r7

/-- The masses of all closes and of the closes after the first, each with its coefficient. -/
def m1 : ℕ := Nat.add (Nat.mul s.c1 s.d1.mass) (Nat.add (Nat.mul s.c2 s.d2.mass)
  (Nat.add (Nat.mul s.c3 s.d3.mass) (Nat.add (Nat.mul s.c4 s.d4.mass) (Nat.add (Nat.mul s.c5 s.d5.mass)
    (Nat.add (Nat.mul s.c6 s.d6.mass) (Nat.add (Nat.mul s.c7 s.d7.mass) (Nat.add (Nat.mul s.c8 s.d8.mass)
      (Nat.add (Nat.mul s.c9 s.d9.mass) (Nat.mul s.c10 s.d10.mass)))))))))
def m0 : ℕ := Nat.add (Nat.mul s.c0 s.d0.mass) s.m1
def mx : ℕ := Nat.mul (Nat.pow 2 330) s.x.mass

end Load

/-- Lane by lane `l ≤ r`, for lanes below the top bit. -/
def below (top l r : ℕ) : Bool := Nat.beq (Nat.land (Nat.sub (Nat.add r top) l) top) top

def charge (o x : Row) : ℕ := Nat.mul (Nat.mul 466333689655611883520 (Nat.pow 2 300)) (o.dot x)

/-- No lane can reach its top bit. -/
def fits (s : Load) : Bool :=
  Nat.blt (Nat.add (Nat.mul (Nat.mul 466333689655611883520 (Nat.pow 2 300)) s.x.mass)
    (Nat.mul (Nat.pow 2 64) (Nat.add s.m0 s.mx))) (Nat.pow 2 447)

/-- One reserve, 48 columns. `f` and `k` are the bias corrections of the two sides. -/
def line (W : Wide) (s : Load) (f k : ℕ) (o y : Row) (a : ℕ) : Bool :=
  below W.top (Nat.add (charge o s.x) (Nat.add a (Nat.mul f W.one)))
    (Nat.add (Nat.mul (y.dot s.x) (Nat.pow 2 330)) (Nat.mul k W.one))

def lines (W : Wide) (s : Load) : Bool :=
  and (fits s) (force (Nat.mul (Nat.pow 2 63) s.mx) fun f => force (Nat.mul (Nat.pow 2 63) s.m1) fun k =>
    force (Nat.mul (Nat.pow 2 63) s.m0) fun m =>
      and (line W s f k W.o0 W.e.r0 (s.a0 W.e)) (and (line W s f m W.o1 W.e.r1 (s.a1 W.e))
        (and (line W s f m W.o2 W.e.r2 (s.a2 W.e)) (and (line W s f m W.o3 W.e.r3 (s.a3 W.e))
          (and (line W s f m W.o4 W.e.r4 (s.a4 W.e)) (and (line W s f m W.o5 W.e.r5 (s.a5 W.e))
            (and (line W s f m W.o6 W.e.r6 (s.a6 W.e)) (line W s f m W.o7 W.e.r7 (s.a7 W.e)))))))))

/-- Reads the walk and the twelve rows of a site and hands on its `Load`. -/
def load {n : ℕ} (u : Fin n → Row) (i : Fin n) (w : Walk n) (K : Load → Bool) : Bool :=
  fetch (u i) fun x =>
  fetch (u w.cells[0].1) fun d0 => fetch (u w.cells[1].1) fun d1 => fetch (u w.cells[2].1) fun d2 =>
  fetch (u w.cells[3].1) fun d3 => fetch (u w.cells[4].1) fun d4 => fetch (u w.cells[5].1) fun d5 =>
  fetch (u w.cells[6].1) fun d6 => fetch (u w.cells[7].1) fun d7 => fetch (u w.cells[8].1) fun d8 =>
  fetch (u w.cells[9].1) fun d9 => fetch (u w.cells[10].1) fun d10 =>
  force w.cells[0].2.toNat fun a0 => force w.cells[1].2.toNat fun a1 =>
  force w.cells[2].2.toNat fun a2 => force w.cells[3].2.toNat fun a3 =>
  force w.cells[4].2.toNat fun a4 => force w.cells[5].2.toNat fun a5 =>
  force w.cells[6].2.toNat fun a6 => force w.cells[7].2.toNat fun a7 =>
  force w.cells[8].2.toNat fun a8 => force w.cells[9].2.toNat fun a9 =>
  force (Nat.mul a0 a1) fun p2 => force (Nat.mul p2 a2) fun p3 => force (Nat.mul p3 a3) fun p4 =>
  force (Nat.mul p4 a4) fun p5 => force (Nat.mul p5 a5) fun p6 => force (Nat.mul p6 a6) fun p7 =>
  force (Nat.mul p7 a7) fun p8 => force (Nat.mul p8 a8) fun p9 => force (Nat.mul p9 a9) fun p10 =>
  force (close 1 a0 9) fun c0 => force (close a0 a1 8) fun c1 => force (close p2 a2 7) fun c2 =>
  force (close p3 a3 6) fun c3 => force (close p4 a4 5) fun c4 => force (close p5 a5 4) fun c5 =>
  force (close p6 a6 3) fun c6 => force (close p7 a7 2) fun c7 => force (close p8 a8 1) fun c8 =>
  force (close p9 a9 0) fun c9 => force (Nat.mul 649613804 p10) fun c10 =>
    K ⟨x,d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10⟩

/-- The packed test of one site. -/
def wideSite {n : ℕ} (W : Wide) (u : Fin n → Row) (i : Fin n) (w : Walk n) : Bool :=
  load u i w (lines W)

end
end ExtraSites
