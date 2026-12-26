import Growth1324.Upper.Check.Rows.Dense.DecoderLaws

/-! The second half of the dense test, on a batch of one row. `stores_eq` says that the
production `BatchZ.stores` is the light signed test of the same raw words, for either tier and
any sizes. `stores_packed` replaces the signed test by the packed one, once the widths fit.

The remainder has two forms. A pinned field must be zero and its product must pass the zero-width mask. Under the residual bound that product
must be zero. Every other field is rounded, field 0 with the offset of the tier. -/
namespace RowLeaf
open Assembly Graph.Binding Graph.Binding.Mask Coefficient Packed
open P9Leaf (fld nth)

/-! ### A slot of a batch of one row -/

section
variable {n : ℕ} (D : Assembly.Tier n) (d : BlockZ.Data D) (S : ReadZ.Layout D)
  (L : BlockZ.TablesZ D) (P : Policy) (r : Fin 8)

theorem pack_one (s : ℕ) (f : Fin 1 → ℤ) : pack s 1 (BatchZ.extend f) = f 0 := by
  rw [pack,pack,mul_zero,add_zero]
  rfl

theorem gather_one (s : ℕ) (f : Fin 1 → ℤ) : BatchZ.gather s f = f 0 := by
  rw [BatchZ.gather,BatchZ.treeEq,pack_one]

theorem columns_one (s : ℕ) (x : Fin 1 → BlockZ.Key D → ℤ) :
    BatchZ.atKey D (BatchZ.columns D s x) = x 0 :=
  funext fun j => by rw [BatchZ.columnsEq,pack_one]

/-- The range test of one field, with `v` the value of the product and `w` the stored output. -/
def fieldOne (t r : ℕ) (P : Policy) (w v : ℤ) (i : Field) : Bool :=
  BlockZ.test (v + (-base (r+1)) * w + BlockZ.lo P r i) (base t)
    (2^(t+1) - 2^(BlockZ.bits P r i)) (2^t)

theorem slot_one (sel : Fin 1 → Bool) (w : Fin 1 → FreeRound.Vec)
    (x : Fin 1 → BlockZ.Key D → ℤ) :
    BatchZ.slot sel w D d S L P r (BatchZ.atKey D (BatchZ.columns D (L.t+1) x))
        (BatchZ.gather (L.t+1) (fun _ : Fin 1 => 1)) = true ↔
      (sel 0 = true → (BlockZ.outputOK D L (w 0) = true ∧ ∀ j, BlockZ.pad P j → w 0 j = 0) ∧
        ∀ i, fieldOne L.t d.r P (w 0 i) (BatchZ.product D d S r i (x 0)) i = true) := by
  rw [columns_one,gather_one]
  by_cases live : sel 0 = true
  · rw [BatchZ.slot,ite_eq_left ⟨0,live⟩,Bool.and_eq_true,BatchZ.protectSpec,imp_iff_right live]
    refine and_congr ⟨fun h => h 0 live,fun h b _ => ?_⟩ ?_
    · obtain rfl : b = 0 := Subsingleton.elim _ _
      exact h
    have s : BatchZ.selectAt sel 0 = true := live
    have b1 : BlockZ.bias L.t 1 = base L.t := by rw [BlockZ.bias,pack,pack,mul_zero,add_zero]
    have m1 (u : ℕ → ℕ) : BlockZ.mask L.t 1 (BatchZ.selectAt sel) u = 2^(L.t+1) - 2^(u 0) := by
      rw [BlockZ.mask,digits,digits,s,mul_zero,add_zero]
      rfl
    have t1 : BlockZ.target L.t 1 (BatchZ.selectAt sel) = 2^L.t := by
      rw [BlockZ.target,digits,digits,s,mul_zero,add_zero]
      rfl
    unfold BatchZ.fields
    dsimp only
    rw [PayCheck.all_sites,b1,m1,m1,t1]
    refine forall_congr' fun i => ?_
    have res : BatchZ.residual sel w D d S L P r i (x 0) 1 =
        BatchZ.product D d S r i (x 0) + (-base (d.r+1)) * w 0 i + BlockZ.lo P d.r i := by
      rw [BatchZ.residual,gather_one,BatchZ.takeW,ite_eq_left live,mul_one]
    have msk : (if BlockZ.pad P i then 2^(L.t+1) - 2^0 else 2^(L.t+1) - 2^(d.r+1)) =
        2^(L.t+1) - 2^(BlockZ.bits P d.r i) := by
      unfold BlockZ.bits
      split <;> rfl
    rw [res,msk,fieldOne]
  · have dead : ¬ ∃ b, sel b = true := by
      rintro ⟨b,hb⟩
      obtain rfl : b = 0 := Subsingleton.elim _ _
      exact live hb
    rw [BatchZ.slot,ite_eq_right dead]
    exact iff_of_true rfl fun h => absurd h live

theorem out_iff (w : FreeRound.Vec) : BlockZ.outputOK D L w = true ↔ ∀ j, |w j| ≤ L.wc := by
  refine ⟨BatchZ.uncap D L w,fun h => ?_⟩
  unfold BlockZ.outputOK
  exact @decide_eq_true _ (_) h
end

/-! ### The remainder -/

theorem pinned_eq {z : Size} {P : Policy} (hw : z.w = P.width) (j : Field) :
    pinned z j.val = BlockZ.pad P j := by
  have e : 0 < j.val ↔ j ≠ 0 := by
    rw [Nat.pos_iff_ne_zero,ne_eq,ne_eq,Fin.ext_iff]
    exact Iff.rfl
  rw [Bool.eq_iff_iff,BlockZ.pad,decide_eq_true_eq,pinned,Bool.and_eq_true,Bool.and_eq_true,
    Nat.blt_eq,Nat.ble_eq,Nat.blt_eq,hw,e]

theorem bits_eq {z : Size} {P : Policy} {r : ℕ} (hw : z.w = P.width) (hr : z.r = r) (j : Field) :
    2^(BlockZ.bits P r j) = cond (pinned z j.val) 1 (Nat.pow 2 (Nat.succ z.r)) := by
  rw [BlockZ.bits,pinned_eq hw j,hr]
  cases BlockZ.pad P j <;> rfl

theorem lo_eq {z : Size} {P : Policy} {r : ℕ} (hw : z.w = P.width) (hr : z.r = r)
    (ho : (z.off : ℤ) = P.offset) (j : Field) : (lo z j.val : ℤ) = BlockZ.lo P r j := by
  subst hr
  have pos : 0 < 2^(z.r+1) := Nat.two_pow_pos _
  unfold lo BlockZ.lo
  by_cases c : j = 0
  · subst c
    rw [ite_eq_left rfl,← ho]
    change (((z.off+1)*2^(z.r+1)-1 : ℕ) : ℤ) = _
    have le : 1 ≤ (z.off+1)*2^(z.r+1) := Nat.mul_pos (Nat.succ_pos _) pos
    rw [Int.natCast_sub le,Int.natCast_mul]
    push_cast
    ring
  · have b : Nat.beq j.val 0 = false := by
      rw [← Bool.not_eq_true,Nat.beq_eq]
      exact fun e => c (Fin.ext e)
    rw [ite_eq_right c,b,← hw]
    change ((cond (Nat.blt j.val z.w) (2^z.r) (cond (Nat.blt j.val 20) 0 (2^(z.r+1)-1)) : ℕ) : ℤ)
      = _
    by_cases e : j.val < z.w
    · have o : Nat.blt j.val z.w = true := by rw [Nat.blt_eq]; exact e
      rw [ite_eq_left e,o]
      rfl
    · have o : Nat.blt j.val z.w = false := by rw [← Bool.not_eq_true,Nat.blt_eq]; exact e
      rw [ite_eq_right e,o]
      by_cases f : j.val < 20
      · have k : Nat.blt j.val 20 = true := by rw [Nat.blt_eq]; exact f
        rw [ite_eq_left f,k]
        rfl
      · have k : Nat.blt j.val 20 = false := by rw [← Bool.not_eq_true,Nat.blt_eq]; exact f
        rw [ite_eq_right f,k]
        change ((2^(z.r+1)-1 : ℕ) : ℤ) = _
        rw [Int.natCast_sub pos]
        rfl

theorem rest_iff {z : Size} {P : Policy} {r : ℕ} (hw : z.w = P.width) (hr : z.r = r)
    (ho : (z.off : ℤ) = P.offset) (t cap out : ℕ) (j : Field) (v : ℤ) :
    rest z t cap out j.val v = true ↔ |fld z.wo out j.val| ≤ (cap : ℤ) ∧
      (BlockZ.pad P j → fld z.wo out j.val = 0) ∧
      fieldOne t r P (fld z.wo out j.val) v j = true := by
  unfold rest fieldOne BlockZ.test
  rw [Bool.and_eq_true,Bool.and_eq_true,within_iff,Nat.beq_eq,decide_eq_true_eq,
    bits_eq hw hr j,← lo_eq hw hr ho j,← pinned_eq hw j]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · cases pinned z j.val with
    | false => exact iff_of_true rfl fun e => absurd e Bool.false_ne_true
    | true =>
      change isZero _ = true ↔ _
      rw [isZero_iff]
      exact ⟨fun e _ => e,fun e => e rfl⟩
  · subst hr
    have e : Int.add
          (Int.sub v (Int.mul (fld z.wo out j.val) (Int.ofNat (Nat.pow 2 (Nat.succ z.r)))))
          (Int.ofNat (Nat.add (lo z j.val) (Nat.pow 2 t))) =
        v + (-base (z.r+1)) * fld z.wo out j.val + (lo z j.val : ℤ) + base t := by
      change v - fld z.wo out j.val * base (z.r+1) + ((lo z j.val + 2^t : ℕ) : ℤ) = _
      rw [Int.natCast_add]
      change v - fld z.wo out j.val * base (z.r+1) + ((lo z j.val : ℤ) + base t) = _
      ring
    rw [e]
    exact Iff.rfl

/-! ### The product, one slot, one row -/

section
variable {n : ℕ} {D : Assembly.Tier n} {d : BlockZ.Data D} {S : ReadZ.Layout D}
  {L : BlockZ.TablesZ D} {V : ReadZ.Words D} {P : Policy} {T : Tier}
  (h : Tied T D d S L V P) {x : BlockZ.Input D} {w : ℕ} {g : ℤ} {b : ℕ} (hx : Cell T.z x w g b)
include h hx

/-- `BatchZ.product` is the light signed product of the same raw words, for every slot and
field of either tier. -/
theorem product_eq (R : Rows) (i : ℕ) (s : Fin 8) (j : Field) :
    BatchZ.product D d S s j (BlockZ.dataVec D x) =
      prodZ T.z w g b (slotOf T R i s.val) j.val := by
  rw [prodZ_eq,BatchZ.product]
  refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_)
  · rw [h.inv,cols,h.k]
    by_cases c : j.val < D.k
    · have e : Nat.blt j.val D.k = true := by rw [Nat.blt_eq]; exact c
      have a : nth (slotOf T R i s.val).a j.val = T.A s.val j.val := P9Leaf.nth_map (h.k ▸ c)
      rw [dite_eq_left c,e,a]
      refine Eq.trans ?_ (sum_cols D.k fun c => fld T.z.wx w c * fld T.z.wa (T.A s.val j.val) c)
      refine Finset.sum_congr rfl fun c _ => ?_
      change x.X c * _ = _
      rw [hx.X,h.A]
    · have e : Nat.blt j.val D.k = false := by rw [← Bool.not_eq_true,Nat.blt_eq]; exact c
      rw [dite_eq_right c,e]
      rfl
  · change x.G * _ = _
    rw [hx.G,h.c]
    rfl
  · have len : (slotOf T R i s.val).r.length = D.l := by
      rw [slotOf,List.length_map,List.length_range,h.l]
    rw [P9Leaf.sumFrom_eq,len,Finset.sum_range]
    refine Finset.sum_congr rfl fun l _ => ?_
    have a : nth (slotOf T R i s.val).r l.val = T.R s.val l.val :=
      P9Leaf.nth_map (l.isLt.trans_eq h.l.symm)
    rw [a,Nat.zero_add]
    change x.B l * _ = _
    rw [hx.B,h.R]

/-- One slot of a singleton batch, for either value of the selection Boolean. -/
theorem slot_eq (R : Rows) (i : ℕ) (s : Fin 8) (sel : Bool) (o : FreeRound.Vec)
    (ho : ∀ j : Field, o j = fld T.z.wo (slotOf T R i s.val).out j.val) :
    BatchZ.slot (fun _ : Fin 1 => sel) (fun _ => o) D d S L P s
        (BatchZ.atKey D (BatchZ.columns D (L.t+1) fun _ : Fin 1 => BlockZ.dataVec D x))
        (BatchZ.gather (L.t+1) (fun _ : Fin 1 => 1)) = true ↔
      cond sel (P9Leaf.each (fun j => rest T.z T.t T.cap (slotOf T R i s.val).out j
        (prodZ T.z w g b (slotOf T R i s.val) j)) 26) true = true := by
  rw [slot_one]
  cases sel with
  | false => exact iff_of_true (fun e => absurd e Bool.false_ne_true) rfl
  | true =>
    have field (j : Field) := rest_iff h.w h.r h.off T.t T.cap (slotOf T R i s.val).out j
      (prodZ T.z w g b (slotOf T R i s.val) j.val)
    rw [imp_iff_right rfl,Bool.cond_true,P9Leaf.each_iff,out_iff]
    simp only [ho]
    constructor
    · intro a j hj
      refine (field ⟨j,hj⟩).mpr ⟨?_,a.1.2 ⟨j,hj⟩,?_⟩
      · rw [h.cap]
        exact a.1.1 ⟨j,hj⟩
      · rw [h.t,← product_eq h hx R i s ⟨j,hj⟩]
        exact a.2 ⟨j,hj⟩
    · intro a
      have k (j : Field) := (field j).mp (a j.val j.isLt)
      refine ⟨⟨fun j => ?_,fun j => (k j).2.1⟩,fun j => ?_⟩
      · rw [← h.cap]
        exact (k j).1
      · have e := (k j).2.2
        rw [h.t,← product_eq h hx R i s j] at e
        exact e
end

theorem used_eq (u s : ℕ) : P9Leaf.used u s = u.testBit s := by
  rw [Nat.testBit_eq_decide_div_mod_eq,Bool.eq_iff_iff,decide_eq_true_eq]
  unfold P9Leaf.used
  rw [Nat.beq_eq]
  change (u >>> s) % 2 = 1 ↔ _
  rw [Nat.shiftRight_eq_div_pow]

/-- The store test of a batch of one stored row, for either tier. The use word must be a byte,
which `fitsRow` checks in a leaf. -/
theorem stores_eq {z : Sharded.Input} {a : BlockZ.PlanZ z} {v : ReadZ.PlanR a}
    {S : KeyPack.Store} {R : Rows} {T : Tier} {t : Bool} {i : BatchZ.Addr}
    (h : Tied T (z.data.tiers t) (a.data t) (v.layout t) (a.constants t) (v.words t)
      (z.policy t)) (same : z.data.p.coarse i.val = t) (r : At v S T.z R i)
    (byte : R.use i.val < 256) :
    BatchZ.stores _ (a.data t) (v.layout t) (a.constants t) (z.policy t)
        (fun _ : Fin 1 => BatchZ.load a t i) (GlobalCheck.payBook z.data) z.data.p (fun _ => i) =
      signed T.z (rowOf T R i.val) := by
  subst same
  have use (s : Fin 8) : decide (Used z.data.p i.val s.val) =
      P9Leaf.used (R.use i.val) s.val := by
    rw [used_eq,Bool.eq_iff_iff,decide_eq_true_eq,r.use]
    exact ⟨fun u => u.2.2.2,fun u => ⟨i.isLt,s.isLt,r.use ▸ byte,u⟩⟩
  have cap (s : Fin 8) : Floor.cap s.val = s :=
    Fin.ext (Nat.min_eq_left (Nat.le_of_lt_succ s.isLt))
  have one (s : Fin 8) := slot_eq h r.cell R i.val s (P9Leaf.used (R.use i.val) s.val)
    ((GlobalCheck.payBook z.data).out i.val s.val) fun j => r.out s j
  have len : (rowOf T R i.val).slots.length = 8 := by
    rw [rowOf,List.length_map,List.length_range]
  have at' (l : ℕ) (hl : l < (rowOf T R i.val).slots.length) :
      (rowOf T R i.val).slots[l] = slotOf T R i.val l := by
    simp only [rowOf,List.getElem_map,List.getElem_range]
  rw [Bool.eq_iff_iff,BatchZ.loadEq]
  unfold BatchZ.stores signed
  simp only [BatchZ.lookupEq,use,cap,P9Leaf.force_eq]
  rw [PayCheck.all_sites,P9Leaf.eachFrom_iff]
  constructor
  · intro all l hl
    rw [at' l hl,Nat.zero_add]
    exact (one ⟨l,len ▸ hl⟩).mp (all ⟨l,len ▸ hl⟩)
  · intro all s
    have e := all s.val (len.symm ▸ s.isLt)
    rw [at',Nat.zero_add] at e
    exact (one s).mpr e

theorem slots_len (T : Tier) (R : Rows) (i : ℕ) :
    ∀ y ∈ (rowOf T R i).slots, y.r.length ≤ T.z.l := by
  intro y hy
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hy
  rw [slotOf,List.length_map,List.length_range]

/-- The same with the packed arm, for any lanes that pass the width check of the tier. -/
theorem stores_packed {z : Sharded.Input} {a : BlockZ.PlanZ z} {v : ReadZ.PlanR a}
    {S : KeyPack.Store} {R : Rows} {T : Tier} {t : Bool} {i : BatchZ.Addr}
    (h : Tied T (z.data.tiers t) (a.data t) (v.layout t) (a.constants t) (v.words t)
      (z.policy t)) (same : z.data.p.coarse i.val = t) (r : At v S T.z R i)
    (byte : R.use i.val < 256) {q : P9Leaf.Lanes} (hq : fitsLanes T.z q = true) :
    BatchZ.stores _ (a.data t) (v.layout t) (a.constants t) (z.policy t)
        (fun _ : Fin 1 => BatchZ.load a t i) (GlobalCheck.payBook z.data) z.data.p (fun _ => i) =
      packed T.z q (rowOf T R i.val) := by
  rw [stores_eq h same r byte,packed_eq_signed hq _ (slots_len T R i.val)]

end RowLeaf
