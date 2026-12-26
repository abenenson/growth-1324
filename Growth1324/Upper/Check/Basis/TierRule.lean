import Growth1324.Upper.Check.Payments.Columns.ColumnPremise
import Growth1324.Upper.Check.Walks.SitePayments
import Growth1324.Upper.Check.Receipts.Evidence
import Growth1324.Upper.Check.Production.TableReaders

/-! The packed basis check of a whole tier without looking at a site.

`BasisZ.check` compares a column with a mix of the 26 thin feature columns. If the column is the
dot product itself, the comparison is an identity, and what is left is the room for the largest
entry. That room depends only on the weights and on the 26 sizes of the thin columns. -/
namespace PriceBasis
open PayPack PayTab

variable {n l : ℕ}

theorem peak_le {f : Packed.Vec} {B : ℤ} (hB : 0 ≤ B) (h : ∀ i, i < n → |f i| ≤ B) :
    PayBlocks.peak n f ≤ B := by
  induction n generalizing f with
  | zero => exact hB
  | succ n ih =>
    exact max_le (h 0 (Nat.succ_pos n)) (ih fun i hi => h (i+1) (Nat.succ_lt_succ hi))

/-- The size field of a mix. It needs the sizes of the columns and not their words. -/
def mixSize (size : Fin 26 → ℤ) (v : FreeRound.Vec) : ℤ := ∑ j, |v j| * size j

def fits (β m : ℤ) : Bool := decide (m ≤ β ∧ 2*m < Packed.base 152)

/-- The only test left for a table of dot products. -/
def room (T : BasisZ.Tables n l) (size : Fin 26 → ℤ) : Bool :=
  PayCheck.every fun r : Fin 8 => PayCheck.every fun j : Fin l =>
    fits T.βX (mixSize size (T.F r j)) && fits T.βY (mixSize size (T.R r j))

variable {C : PayShare.Columns} {b : PayCheck.Book n} {size : Fin 26 → ℤ}

theorem column_of_dot (pos : 0 < n) (hc : BasisZ.Source C b) (hs : ∀ j, (C.phiThin j).2 = size j)
    {β : ℤ} {v : FreeRound.Vec} {g : Fin n → ℤ} (hg : ∀ i, g i = FreeRound.dot v (b.φ i))
    (ok : fits β (mixSize size v) = true) : BasisZ.column C β v g = true := by
  obtain ⟨lo,hi⟩ := of_decide_eq_true ok
  have m := mixSpec hc.1 hc.2 v
  have e : (mix C.thin offset C.phiThin v).2 = mixSize size v := by
    simp only [mix,mixSize,hs]
  rw [← e] at lo hi
  have same (i : ℕ) (h : i < n) : FreeRound.dot v (extend b.φ i) = BasisZ.extendZ g i := by
    rw [BasisZ.extendZ,dite_eq_left h,hg,extend,dite_eq_left h]
  have nonneg : 0 ≤ (mix C.thin offset C.phiThin v).2 := (abs_nonneg _).trans (m.2 0 pos)
  have top : (PayShift.balanced 152 β n (BasisZ.extendZ g)).2 ≤
      (mix C.thin offset C.phiThin v).2 := by
    rw [PayShift.balanced_eq,PayBlocks.tree_peak _ _ _ _ _ le_rfl]
    exact peak_le nonneg fun i h => (congrArg abs (same i h)).symm.trans_le (m.2 i h)
  exact (BasisPack.check_iff hc.1 m).mpr ⟨⟨top.trans lo,by linarith⟩,same⟩

/-- With a positive site count, valid source columns and matching sizes, dot products pass the tier check if the room test succeeds. -/
theorem check_of_dots (pos : 0 < n) (T : BasisZ.Tables n l) (hc : BasisZ.Source C b)
    (hs : ∀ j, (C.phiThin j).2 = size j)
    (hX : ∀ r j i, T.X r j i = FreeRound.dot (T.F r j) (b.φ i))
    (hY : ∀ r j i, T.Y r j i = FreeRound.dot (T.R r j) (b.φ i))
    (ok : room T size = true) : BasisZ.check T C = true := by
  simp only [room,PayCheck.all_sites,Bool.and_eq_true] at ok
  simp only [BasisZ.check,PayCheck.all_sites,Bool.and_eq_true]
  exact fun r j => ⟨column_of_dot pos hc hs (hX r j) (ok r j).1,
    column_of_dot pos hc hs (hY r j) (ok r j).2⟩

/-- One wrong entry is refused, wherever it is. -/
theorem column_refused (hc : BasisZ.Source C b) {β : ℤ} {v : FreeRound.Vec} {g : Fin n → ℤ}
    (i : Fin n) (ne : g i ≠ FreeRound.dot v (b.φ i)) : BasisZ.column C β v g = false := by
  apply Bool.eq_false_of_not_eq_true
  intro ok
  have h := ((BasisPack.check_iff hc.1 (mixSpec hc.1 hc.2 v)).mp ok).2 i.val i.isLt
  rw [atIndex,BasisZ.extendZ,dite_eq_left i.isLt] at h
  exact ne h.symm

/-- `TableCodec.basis` with the major columns computed from the weights instead of stored. -/
def rule (φ W : TableCodec.Bank) (n l : ℕ) : BasisZ.Tables n l :=
  { TableCodec.basis φ W W n l with
    Y := fun s j i => FreeRound.dot (TableCodec.embed W (7*(8*j.val+s.val)))
      fun q => TableCodec.phi φ i.val q.val }

theorem dot_axis (f : FreeRound.Vec) (p : Prop) [Decidable p] {q : ℕ} (hq : q < 26) :
    FreeRound.dot (fun c => if p ∧ c.val = q then 1 else 0) f = if p then f ⟨q,hq⟩ else 0 := by
  unfold FreeRound.dot
  split
  next hp =>
    rw [Finset.sum_eq_single ⟨q,hq⟩]
    · beta_reduce
      rw [ite_eq_left ⟨hp,rfl⟩,one_mul]
    · intro c _ ne
      beta_reduce
      rw [ite_eq_right fun h => ne (Fin.ext h.2),zero_mul]
    · exact fun h => (h (Finset.mem_univ _)).elim
  next hp =>
    refine Finset.sum_eq_zero fun c _ => ?_
    beta_reduce
    rw [ite_eq_right fun h => hp h.1,zero_mul]

/-- With valid source columns, matching features and sizes, and a positive site count, one room test covers 16*l columns (768 for l = 48). -/
theorem check_rule (φ W : TableCodec.Bank) (pos : 0 < n) (hc : BasisZ.Source C b)
    (hs : ∀ j, (C.phiThin j).2 = size j)
    (hφ : ∀ i j, b.φ i j = TableCodec.phi φ i.val j.val)
    (ok : room (rule φ W n l) size = true) : BasisZ.check (rule φ W n l) C = true := by
  have same (i : Fin n) : b.φ i = fun q => TableCodec.phi φ i.val q.val :=
    funext fun j => hφ i j
  refine check_of_dots pos _ hc hs (fun r j i => ?_) (fun r j i => ?_) ok
  · rw [same]
    exact (dot_axis (fun q => TableCodec.phi φ i.val q.val) (j.val/6 = r.val)
      (show 20 + j.val%6 < 26 by omega)).symm
  · rw [same]
    rfl

open Gauge in
/-- The field `packed` of `GaugeMask.Evidence` for one tier of a packet. Its premises are the
readiness of the cache, the payment column check, matching sizes and features, the sheet form and the room test. -/
theorem packed_of_pre (p : Packet) (v : TreeCache (input p)) (C : PayShare.Columns) (t : Bool)
    (φ W : TableCodec.Bank) (ready : Ready (input p) v) (pre : PaySite.pre (input p) v C = true)
    (hs : ∀ j, (C.phiThin j).2 = size j)
    (hφ : ∀ i j, signed (input p) v i j = TableCodec.phi φ i.val j.val)
    (form : (p.sheets t).basis = rule φ W 16796 (p.sheets t).l)
    (ok : room (rule φ W 16796 (p.sheets t).l) size = true) :
    BasisZ.check (tables p t) C = true := by
  have hc : BasisZ.Source C (GlobalCheck.payBook (input p).data) :=
    BasisZ.source_group C (by rw [← treeSigned_eq _ _ ready]; exact pre)
  have h := check_rule (n := 16796) φ W (by decide) hc hs
    (fun i j => (congrFun (congrFun (treeSigned_eq _ _ ready) i) j).symm.trans (hφ i j)) ok
  exact (congrArg (fun T => BasisZ.check T C) form).trans h

end PriceBasis
