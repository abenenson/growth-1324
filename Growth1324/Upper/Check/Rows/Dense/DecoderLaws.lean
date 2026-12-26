import Growth1324.Upper.Check.Rows.Dense.SquareTest
import Growth1324.Upper.Check.Rows.Tables.DecodedWords

/-! What a decoder has to supply, for any packet and either tier.

`Tied` compares the constants of one tier with the light `Tier`, once per tier. `Cell` compares
the integers of one stored row with its three words. `At` adds the graph word, the use bits,
the eight outputs and the eight words that the row reads. No size is fixed here. In
particular the rank is `D.r` and must be positive, and the column count is `D.k`.

`Table` covers vectors and tiers globally. `At.of_table` also needs the cell, graph word, use bits and policy widths. -/

namespace RowLeaf
open Assembly Graph.Binding Graph.Binding.Mask Coefficient
open P9Leaf (fld)

variable {n : ℕ} {D : Assembly.Tier n}

/-- One tier. The caps are natural numbers, so a negative cap has no light form. -/
structure Tied (T : Tier) (D : Assembly.Tier n) (d : BlockZ.Data D) (S : ReadZ.Layout D)
    (L : BlockZ.TablesZ D) (V : ReadZ.Words D) (P : Policy) : Prop where
  k : T.z.k = D.k
  l : T.z.l = D.l
  w : T.z.w = P.width
  off : (T.z.off : ℤ) = P.offset
  r : T.z.r = d.r
  t : T.t = L.t
  cap : (T.cap : ℤ) = L.wc
  cx : ∀ c : Col D.k, (T.cx (c.1.val*D.k+c.2.val) : ℤ) = L.cap (.inl c)
  cg : (T.cg : ℤ) = L.cap (.inr (.inl ()))
  cb : ∀ l : Fin D.l, (T.cb l.val : ℤ) = L.cap (.inr (.inr l))
  u : T.u = L.u
  h : T.h = L.b
  m : T.m = D.r
  rank : 0 < D.r
  e : T.e = 10+D.t
  a : ∀ c : Col D.k, T.a (c.1.val*D.k+c.2.val) = D.a c
  H : ∀ c : Col D.k, T.H (c.1.val*D.k+c.2.val) = L.H c
  sh : T.sh = S.h
  tv : T.tv = V.t
  cv : (T.cv : ℤ) = V.wc
  absent : T.cv < 2^(T.z.wo-1)
  Vx : ∀ (s : Fin 8) (j : Fin D.k), T.Vx s.val j.val = V.C s (.inl j)
  Vb : ∀ (s : Fin 8) (l : Fin D.l), T.Vb s.val l.val = V.C s (.inr l)
  inv : ∀ i : Field, S.inv i = if h : i.val < D.k then some ⟨i.val,h⟩ else none
  A : ∀ (s : Fin 8) (j : Fin D.k) (c : Col D.k),
    D.A (s,j) c = fld T.z.wa (T.A s.val j.val) (c.1.val*D.k+c.2.val)
  c : ∀ (s : Fin 8) (i : Field), D.c s i = fld T.z.wc (T.c s.val) i.val
  R : ∀ (s : Fin 8) (l : Fin D.l) (i : Field), d.R s l i = fld T.z.wr (T.R s.val l.val) i.val

/-- The integers of one stored row and its input words. -/
structure Cell (z : Size) (x : BlockZ.Input D) (w : ℕ) (g : ℤ) (b : ℕ) : Prop where
  X : ∀ c : Col D.k, x.X c = fld z.wx w (c.1.val*D.k+c.2.val)
  G : x.G = g
  B : ∀ l : Fin D.l, x.B l = fld z.wb b l.val

/-- A word and the vector it stands for. The word 0 may stand for a missing vector. -/
def Stored (wo w : ℕ) (o : Option FreeRound.Vec) : Prop :=
  o = some (fun j => fld wo w j.val) ∨ w = 0 ∧ o = none

/-- What row `i` reads at field value `f`. -/
structure Read (R : Rows) (wo : ℕ) (b : PayCheck.Book n) (p : Plan) (u : CopiesInt) (i f : ℕ) :
    Prop where
  word : f ≠ 6918 → Stored wo (wordAt R (R.up i) f) (get b p u i ((f : ℤ)-6918))
  narrow : (or (R.up i) (and (Nat.blt 6918 f) (goal R f))) = narrow p i ((f : ℤ)-6918)

/-- One row. Only the words that its test reads occur. -/
structure At {z : Sharded.Input} {a : BlockZ.PlanZ z} (v : ReadZ.PlanR a) (S : KeyPack.Store)
    (q : Size) (R : Rows) (i : BatchZ.Addr) : Prop where
  up : R.up i.val = z.data.p.coarse i.val
  cell : Cell q (a.values i) (R.x i.val) (R.g i.val) (R.b i.val)
  row : R.row i.val = S.row i.val
  use : R.use i.val = z.data.p.use i.val
  width : ∀ t, R.width t = (z.policy t).width
  out : ∀ (s : Fin 8) (j : Field), (GlobalCheck.payBook z.data).out i.val s.val j =
    fld q.wo (R.out (8*i.val+s.val)) j.val
  read : ∀ s : Fin 8, Read R q.wo (GlobalCheck.payBook z.data) z.data.p z.data.u i.val
    (code (S.row i.val) s.val)

/-- The stored vectors of all rows and labels. -/
structure Table (R : Rows) (wo : ℕ) (b : PayCheck.Book n) (p : Plan) (u : CopiesInt) : Prop where
  up : ∀ q, R.up q = p.coarse q
  out : ∀ q s, s < 8 → ∀ j : Field, b.out q s j = fld wo (R.out (8*q+s)) j.val
  label : ∀ (l : ℕ) (j : Field), b.label l j = fld wo (R.label l) j.val
  copy : ∀ q s, s < 8 → Stored wo (R.copy (8*q+s)) (u.dest q s)
  tag : ∀ l, Stored wo (R.tag l) (u.label l)

/-- The word behind a code, for every field value and both kinds of reader. -/
theorem Read.of_table {R : Rows} {wo : ℕ} {b : PayCheck.Book n} {p : Plan} {u : CopiesInt}
    (h : Table R wo b p u) (i f : ℕ) : Read R wo b p u i f := by
  have g : goal R f = p.coarse ((f-6919)/8) := h.up _
  constructor
  · intro ne
    unfold Coefficient.get wordAt
    rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · have c : Nat.blt f 6918 = true := by rw [Nat.blt_eq]; exact lt
      have e : (-((f : ℤ)-6918)).toNat = 6918-f := by omega
      rw [ite_eq_right (by omega),ite_eq_left (by omega),e,c,h.up i]
      cases p.coarse i with
      | true => exact h.tag _
      | false => exact .inl (congrArg some (funext fun j => h.label _ j))
    · have c : Nat.blt f 6918 = false := by rw [← Bool.not_eq_true,Nat.blt_eq]; omega
      have e : ((f : ℤ)-6918).toNat-1 = f-6919 := by omega
      have m : 8*((f-6919)/8)+(f-6919)%8 = f-6919 := Nat.div_add_mod _ _
      have lt : (f-6919)%8 < 8 := Nat.mod_lt _ (by decide)
      rw [ite_eq_right (by omega),ite_eq_right (by omega)]
      dsimp only
      rw [e,c,g,h.up i]
      have o := h.out ((f-6919)/8) _ lt
      have k := h.copy ((f-6919)/8) _ lt
      rw [m] at o k
      cases p.coarse i <;> cases p.coarse ((f-6919)/8)
      · exact .inl (congrArg some (funext o))
      · exact .inl (congrArg some (funext o))
      · exact k
      · exact .inl (congrArg some (funext o))
  · unfold Coefficient.narrow
    have e : ((f : ℤ)-6918).toNat-1 = f-6919 := by omega
    have d : decide (0 < (f : ℤ)-6918) = Nat.blt 6918 f := by
      rw [Bool.eq_iff_iff,decide_eq_true_eq,Nat.blt_eq]
      omega
    rw [g,h.up i,e,d]

theorem At.of_table {z : Sharded.Input} {a : BlockZ.PlanZ z} {v : ReadZ.PlanR a}
    {S : KeyPack.Store} {q : Size} {R : Rows} (i : BatchZ.Addr)
    (h : Table R q.wo (GlobalCheck.payBook z.data) z.data.p z.data.u)
    (cell : Cell q (a.values i) (R.x i.val) (R.g i.val) (R.b i.val))
    (row : R.row i.val = S.row i.val) (use : R.use i.val = z.data.p.use i.val)
    (width : ∀ t, R.width t = (z.policy t).width) : At v S q R i :=
  ⟨h.up _,cell,row,use,width,fun s j => h.out _ _ s.isLt j,fun _ => Read.of_table h _ _⟩

/-! ### Sums and tests over the columns of a row -/

theorem forceZ_eq {α : Type} (z : ℤ) (f : ℤ → α) : forceZ z f = f z := by
  cases z with
  | ofNat n => exact P9Leaf.force_eq n fun n => f (Int.ofNat n)
  | negSucc n => exact P9Leaf.force_eq n fun n => f (Int.negSucc n)

theorem within_iff (z : ℤ) (c : ℕ) : within z c = true ↔ |z| ≤ (c : ℤ) := by
  unfold within
  rw [Nat.ble_eq,Int.abs_eq_natAbs,Int.ofNat_le]

theorem nonneg_iff (z : ℤ) : nonneg z = true ↔ 0 ≤ z := by
  unfold nonneg
  rw [Nat.beq_eq]
  change (-z).toNat = 0 ↔ 0 ≤ z
  omega

theorem isZero_iff (z : ℤ) : isZero z = true ↔ z = 0 := by
  unfold isZero
  rw [Nat.beq_eq]
  exact Int.natAbs_eq_zero

open Finset in
theorem sum_cols (k : ℕ) (G : ℕ → ℤ) :
    ∑ c : Fin 8 × Fin k, G (c.1.val*k+c.2.val) = ∑ c ∈ range (8*k), G c := by
  rw [Finset.sum_range,← (finProdFinEquiv (m := 8) (n := k)).sum_comp]
  refine sum_congr rfl fun c _ => congrArg G ?_
  rw [finProdFinEquiv_apply_val]
  ring

theorem each_cols (k : ℕ) (p : ℕ → Prop) :
    (∀ c, c < 8*k → p c) ↔ ∀ (r : Fin 8) (c : Fin k), p (r.val*k+c.val) := by
  constructor
  · intro h r c
    refine h _ ?_
    calc
      r.val*k+c.val < r.val*k+k := Nat.add_lt_add_left c.isLt _
      _ = (r.val+1)*k := by ring
      _ ≤ 8*k := Nat.mul_le_mul_right k r.isLt
  · intro h c hc
    have kp : 0 < k := by omega
    have lt : c / k < 8 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hc)
    have e : p (c/k*k+c%k) := h ⟨c/k,lt⟩ ⟨c%k,Nat.mod_lt _ kp⟩
    rwa [Nat.mul_comm,Nat.div_add_mod] at e

end RowLeaf
