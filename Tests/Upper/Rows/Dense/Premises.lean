import Growth1324.Upper.Check.Rows.Dense.WholeRow

/-! For `Packable` tiers and rows with matching widths on both tiers, `Tied` and `At` hold at each row's selected tier.

`packet h R` is a `Gauge.Packet` built from tiers `T` with `h : Packable T wo` and row words `R`.
Fields that no row test reads hold placeholders, so the packet proves nothing about a header, a
tree or a payment. It has no table and names no file.

`shaped C` fixes the two test shapes, coarse with rank 12 and fine with rank 14.
Every other constant comes from `C` and stays free. -/
namespace RowLeaf
open Assembly Graph.Binding Graph.Binding.Mask Coefficient
open P9Leaf (fld)

noncomputable section

/-- What a packet needs beyond the numbers: columns fit in 26 fields, the rank is positive, the
input scale is at least 10, the outputs of both tiers have the same width, and the range of the
reads misses the word 0. -/
structure Packable (T : Bool → Tier) (wo : ℕ) : Prop where
  k : ∀ t, (T t).z.k ≤ 26
  m : ∀ t, 0 < (T t).m
  e : ∀ t, 10 ≤ (T t).e
  out : ∀ t, (T t).z.wo = wo
  cv : ∀ t, (T t).cv < 2^(wo-1)

/-! ### Placeholders -/

def noWord (s : ℕ) : RowSource.Word s :=
  ⟨0,0,Vector.replicate 0 (0,.down),fun _ => (0,.down),0,0,0,0,0⟩

def noRow (m t : ℕ) : RowSource.Row m t :=
  ⟨noWord 60,noWord 60,noWord 30,noWord 0,Vector.replicate m ⟨0,0,0,0⟩,noWord t,noWord 30,
    0,0,⟨[],fun _ => 0,0,0,0⟩⟩

def noMove : Unified.Move where
  m := 0
  layout := ⟨0,40,0,0,fun i => i.elim0,fun _ => 0,0,Fin.castLEEmb (Nat.zero_le 26),
    fun i => i.elim0,0,0,fun i => i.elim0⟩
  z := fun _ i => i.elim0
  dest := fun _ _ => 0
  label := fun _ => 0

/-! ### One tier -/

def sheet (T : Tier) (hk : T.z.k ≤ 26) : Gauge.Sheet where
  k := T.z.k
  r := T.m
  m := T.m + 8 * T.z.k
  l := T.z.l
  pick := Fin.castLEEmb hk
  idx := finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv.symm)
  pack := ⟨0,0,0,fun _ => .down,0,0,0,0,fun _ _ => 0⟩
  A := fun a c => fld T.z.wa (T.A a.1.val a.2.val) (c.1.val*T.z.k+c.2.val)
  H := fun _ _ => 0
  Z := fun _ _ => 0
  a := fun c => T.a (c.1.val*T.z.k+c.2.val)
  dual := fun _ => 0
  z := 0
  X := fun _ _ => 0
  word := fun _ => 0
  t := T.e - 10
  w := 0
  c := fun s i => fld T.z.wc (T.c s.val) i.val
  table := Vector.replicate _ (noRow _ _)
  basis := ⟨0,0,0,0,fun _ _ _ => 0,fun s l i => fld T.z.wr (T.R s.val l.val) i.val,
    fun _ _ _ => 0,fun _ _ _ => 0⟩

def layout (T : Tier) (hk : T.z.k ≤ 26) : Gauge.Layout (sheet T hk) where
  r := T.z.r
  g := 0
  a := 0
  h := T.sh
  inv := fun i => if h : i.val < T.z.k then some ⟨i.val,h⟩ else none
  constants := ⟨T.t,T.cap,
    Sum.elim (fun c => T.cx (c.1.val*T.z.k+c.2.val))
      (Sum.elim (fun _ => T.cg) (fun l => T.cb l.val)),
    fun _ _ => 0,T.u,T.h,fun c => T.H (c.1.val*T.z.k+c.2.val)⟩
  words := ⟨T.tv,T.cv,
    fun s => Sum.elim (fun j => T.Vx s.val j.val) (fun l => T.Vb s.val l.val)⟩
  mode := true

/-! ### The packet -/

def store (R : Rows) : KeyPack.Store := ⟨fun _ => 392348,fun _ => 2^176-1,R.row⟩

def plan (R : Rows) : Plan := ⟨R.use,R.up,fun _ => 0,fun _ => true⟩

/-- A copied vector. The word 0 stands for a missing one. -/
def held (wo w : ℕ) : Option FreeRound.Vec :=
  if w = 0 then none else some fun j => fld wo w j.val

theorem held_stored (wo w : ℕ) : Stored wo w (held wo w) := by
  by_cases h : w = 0
  · exact .inr ⟨h,ite_eq_left h⟩
  · exact .inl (ite_eq_right h)

def cell (T : Tier) (hk : T.z.k ≤ 26) (R : Rows) (i : ℕ) :
    BlockZ.Input (RowSource.tier (Gauge.deck (sheet T hk))) where
  X := fun c => fld T.z.wx (R.x i) (c.1.val*T.z.k+c.2.val)
  G := R.g i
  B := fun l => fld T.z.wb (R.b i) l.val
  coarse := R.up i
  code := BatchZ.codesW (R.row i)

variable {T : Bool → Tier} {wo : ℕ}

def packet (h : Packable T wo) (R : Rows) : Gauge.Packet where
  q := fun _ => ⟨0,by decide⟩
  gauge := fun _ => 0
  features := fun _ => []
  tree := ⟨Folded.Order.ao,⟨0,0,0,0,none,none,none,[]⟩,.nil⟩
  h := fun _ => 0
  out := fun c s i => fld wo (R.out (8*c+s)) i.val
  label := fun l i => fld wo (R.label l) i.val
  tags := fun _ => []
  freeGauge := fun _ => 0
  free := ⟨fun _ _ => 0,fun _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ => 0,0⟩
  d := KeyPack.tables (store R)
  p := plan R
  strict := false
  u := ⟨fun c s => held wo (R.copy (8*c+s)),fun l => held wo (R.tag l)⟩
  sheets := fun t => sheet (T t) (h.k t)
  layout := fun t => layout (T t) (h.k t)
  values := fun i => cell (T (R.up i.val)) (h.k _) R i.val
  policy := fun t => ⟨(T t).z.w,(T t).z.off⟩
  move := noMove

abbrev source (h : Packable T wo) (R : Rows) : Sharded.Input := Gauge.input (packet h R)
abbrev blocks (h : Packable T wo) (R : Rows) : BlockZ.PlanZ (source h R) :=
  Unified.blocks (Gauge.packet (packet h R))
abbrev reads (h : Packable T wo) (R : Rows) : ReadZ.PlanR (blocks h R) :=
  Unified.reads (Gauge.packet (packet h R))

/-! ### The premises -/

/-- Either tier of a `Packable` pair is tied to its light form. -/
theorem tied (h : Packable T wo) (R : Rows) (t : Bool) :
    Tied (T t) ((source h R).data.tiers t) ((blocks h R).data t) ((reads h R).layout t)
      ((blocks h R).constants t) ((reads h R).words t) ((source h R).policy t) where
  k := rfl
  l := rfl
  w := rfl
  off := rfl
  r := rfl
  t := rfl
  cap := rfl
  cx := fun _ => rfl
  cg := rfl
  cb := fun _ => rfl
  u := rfl
  h := rfl
  m := rfl
  rank := h.m t
  e := (Nat.add_sub_cancel' (h.e t)).symm
  a := fun _ => rfl
  H := fun _ => rfl
  sh := rfl
  tv := rfl
  cv := rfl
  absent := by
    rw [h.out t]
    exact h.cv t
  Vx := fun _ _ => rfl
  Vb := fun _ _ => rfl
  inv := fun _ => rfl
  A := fun _ _ _ => rfl
  c := fun _ _ => rfl
  R := fun _ _ _ => rfl

theorem table (h : Packable T wo) (R : Rows) :
    Table R wo (GlobalCheck.payBook (source h R).data) (source h R).data.p
      (source h R).data.u where
  up := fun _ => rfl
  out := fun _ _ _ _ => rfl
  label := fun _ _ => rfl
  copy := fun _ _ _ => held_stored _ _
  tag := fun _ => held_stored _ _

theorem at_row (h : Packable T wo) {R : Rows} (hw : ∀ t, R.width t = (T t).z.w) {t : Bool}
    {i : BatchZ.Addr} (same : R.up i.val = t) : At (reads h R) (store R) (T t).z R i := by
  subst same
  refine At.of_table i ?_ ⟨fun _ => rfl,rfl,fun _ => rfl⟩ rfl rfl hw
  rw [h.out]
  exact table h R

/-! ### The two halves and their conjunction -/

theorem packet_before (h : Packable T wo) {R : Rows} (hw : ∀ t, R.width t = (T t).z.w) {t : Bool}
    {i : BatchZ.Addr} (same : R.up i.val = t) :
    BatchZ.beforeWord (reads h R) (store R) t i (BatchZ.load (blocks h R) t i) =
      before (T t) R i.val (R.row i.val) :=
  before_eq (tied h R t) rfl same (at_row h hw same)

theorem packet_stores (h : Packable T wo) {R : Rows} (hw : ∀ t, R.width t = (T t).z.w) {t : Bool}
    {i : BatchZ.Addr} (same : R.up i.val = t) (byte : R.use i.val < 256) :
    BatchZ.stores _ ((blocks h R).data t) ((reads h R).layout t) ((blocks h R).constants t)
        ((source h R).policy t) (fun _ : Fin 1 => BatchZ.load (blocks h R) t i)
        (GlobalCheck.payBook (source h R).data) (source h R).data.p (fun _ => i) =
      signed (T t).z (rowOf (T t) R i.val) :=
  stores_eq (tied h R t) same (at_row h hw same) byte

theorem packet_batch (h : Packable T wo) {R : Rows} (hw : ∀ t, R.width t = (T t).z.w)
    (i : BatchZ.Addr) (byte : R.use i.val < 256) :
    BatchZ.batchWord (reads h R) (store R) (R.up i.val) [i] = row T R i.val :=
  batch_tiers (fun t => tied h R t) (fun _ => rfl) (at_row h hw rfl) byte

/-! ### The two tiers of the certificate -/

/-- Any constants in the two shapes, with rank 12 for the coarse tier and 14 for the fine. -/
def shaped (C : Bool → Tier) (t : Bool) : Tier :=
  { C t with z := cond t coarseSize fineSize, m := cond t 12 14 }

/-- The two conditions left on the constants. -/
def Sound (C : Bool → Tier) : Prop := ∀ t, 10 ≤ (C t).e ∧ (C t).cv < 2^55

theorem ready {C : Bool → Tier} (h : Sound C) : Packable (shaped C) 56 where
  k := (by decide : ∀ t, (cond t coarseSize fineSize).k ≤ 26)
  m := (by decide : ∀ t, 0 < cond t 12 14)
  e := fun t => (h t).1
  out := fun t => by cases t <;> rfl
  cv := fun t => (h t).2

section
variable {C : Bool → Tier} (h : Sound C) {R : Rows}
  (hw : ∀ t, R.width t = (shaped C t).z.w) (i : BatchZ.Addr)
include hw

/-! Coarse, rank 12: 80 columns, fields 10 to 19 pinned, offset 5. -/

theorem coarse_before (up : R.up i.val = true) :
    BatchZ.beforeWord (reads (ready h) R) (store R) true i
        (BatchZ.load (blocks (ready h) R) true i) =
      before (shaped C true) R i.val (R.row i.val) :=
  packet_before (ready h) hw up

theorem coarse_stores (up : R.up i.val = true) (byte : R.use i.val < 256) :
    BatchZ.stores _ ((blocks (ready h) R).data true) ((reads (ready h) R).layout true)
        ((blocks (ready h) R).constants true) ((source (ready h) R).policy true)
        (fun _ : Fin 1 => BatchZ.load (blocks (ready h) R) true i)
        (GlobalCheck.payBook (source (ready h) R).data) (source (ready h) R).data.p
        (fun _ => i) =
      packed coarseSize coarseLanes (rowOf (shaped C true) R i.val) :=
  stores_packed (tied (ready h) R true) up (at_row (ready h) hw up) byte coarse_fits

/-! Fine, rank 14: 160 columns, no pinned field, offset 3. -/

theorem fine_before (up : R.up i.val = false) :
    BatchZ.beforeWord (reads (ready h) R) (store R) false i
        (BatchZ.load (blocks (ready h) R) false i) =
      before (shaped C false) R i.val (R.row i.val) :=
  packet_before (ready h) hw up

theorem fine_stores (up : R.up i.val = false) (byte : R.use i.val < 256) :
    BatchZ.stores _ ((blocks (ready h) R).data false) ((reads (ready h) R).layout false)
        ((blocks (ready h) R).constants false) ((source (ready h) R).policy false)
        (fun _ : Fin 1 => BatchZ.load (blocks (ready h) R) false i)
        (GlobalCheck.payBook (source (ready h) R).data) (source (ready h) R).data.p
        (fun _ => i) =
      packed fineSize fineLanes (rowOf (shaped C false) R i.val) :=
  stores_packed (tied (ready h) R false) up (at_row (ready h) hw up) byte fine_fits
end

/-! ### The scalars of the certificate layout

The two shapes above are those of the test packet: shift 60, offsets 5 and 3, fields of 48 to 72
bits. The layout of the certificate has shift 40, offset 2 in both tiers, no read shift and caps
of `2^58`, which need wider fields. The results are the same, at these sizes. Fields are biased
here, so words in two's complement have to be converted first. -/

/-- Fields of 64 bits, and of 70 for the extra table so that the sums fit in two lanes. -/
def layoutSize (t : Bool) : Size :=
  ⟨cond t 10 20,cond t 10 20,48,2,39,64,64,64,64,64,70⟩
def layoutLanes (t : Bool) : P9Leaf.Lanes := cond t coarseLanes fineLanes

theorem layout_fits : ∀ t, fitsLanes (layoutSize t) (layoutLanes t) = true := by decide +kernel

/-- Any tables of `C` at the scalars of the layout. -/
def scaled (C : Bool → Tier) (t : Bool) : Tier :=
  { C t with
    z := layoutSize t, t := 127, cap := 2^58, cx := fun _ => 2^58, cg := 2^58
    cb := fun _ => 2^58, u := 319, h := 2^122, m := cond t 12 14, e := 40, sh := 0
    tv := 127, cv := 2^58 }

theorem scaled_ready (C : Bool → Tier) : Packable (scaled C) 64 where
  k := (by decide : ∀ t, (layoutSize t).k ≤ 26)
  m := (by decide : ∀ t, 0 < cond t 12 14)
  e := fun _ => (by decide : 10 ≤ 40)
  out := fun _ => rfl
  cv := fun _ => (by decide +kernel : 2^58 < 2^(64-1))

theorem layout_before (C : Bool → Tier) {R : Rows} (hw : ∀ t, R.width t = cond t 10 20)
    (i : BatchZ.Addr) {t : Bool} (up : R.up i.val = t) :
    BatchZ.beforeWord (reads (scaled_ready C) R) (store R) t i
        (BatchZ.load (blocks (scaled_ready C) R) t i) =
      before (scaled C t) R i.val (R.row i.val) :=
  packet_before (scaled_ready C) hw up

theorem layout_stores (C : Bool → Tier) {R : Rows} (hw : ∀ t, R.width t = cond t 10 20)
    (i : BatchZ.Addr) {t : Bool} (up : R.up i.val = t) (byte : R.use i.val < 256) :
    BatchZ.stores _ ((blocks (scaled_ready C) R).data t) ((reads (scaled_ready C) R).layout t)
        ((blocks (scaled_ready C) R).constants t) ((source (scaled_ready C) R).policy t)
        (fun _ : Fin 1 => BatchZ.load (blocks (scaled_ready C) R) t i)
        (GlobalCheck.payBook (source (scaled_ready C) R).data)
        (source (scaled_ready C) R).data.p (fun _ => i) =
      packed (layoutSize t) (layoutLanes t) (rowOf (scaled C t) R i.val) :=
  stores_packed (tied (scaled_ready C) R t) up (at_row (scaled_ready C) hw up) byte
    (layout_fits t)

#print axioms layout_before
#print axioms layout_stores
#print axioms tied
#print axioms at_row
#print axioms packet_batch
#print axioms coarse_before
#print axioms coarse_stores
#print axioms fine_before
#print axioms fine_stores
end
end RowLeaf
