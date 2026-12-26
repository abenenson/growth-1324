import Growth1324.Upper.Check.Rows.Decode.PresenceGraph
import Growth1324.Upper.Check.Rows.Decode.StoredRow
import Growth1324.Upper.Check.Rows.Dense.Windows.RowBank

/-! The decoder as a `Bank.Decoder`, with `Bank.Decodes` proved for every row and `Bank.Tie`
reduced to one comparison. What is left for a full run is listed as the premises of
`windows`. No row is evaluated here. -/
namespace Decode
open BatchZ BatchZ.Bank Graph.Binding Graph.Binding.Mask

noncomputable section

/-- The row reader and the three tests. The rank comes from the caller, as the interface asks. -/
def reader (F : Files) : Decoder Payload where
  read := fun i => payload F i.val
  before := fun m w => beforeRaw { tierOf F w.coarse with m := m } w.payload w.graph
  signed := fun w => RowLeaf.signed (sizeOf w.coarse)
    (rowRaw (tierOf F w.coarse) w.payload w.use)
  packed := fun w => RowLeaf.packed (sizeOf w.coarse) (lanesOf w.coarse)
    (rowRaw (tierOf F w.coarse) w.payload w.use)

/-- The graph words of the decoder. The other two tables belong to the block dictionary. -/
def store (F : Files) (one oct : ℕ → ℕ) : KeyPack.Store := ⟨one,oct,rowWord F⟩

/-- The bank that the files themselves give. A row that is not served has no entry. -/
def ownBank (F : Files) (p : Plan) (S : KeyPack.Store) : Entries Payload :=
  fun i => (payload F i.val).map (fromPlan p S i)
end

variable {F : Files} (B : Rest) {S : KeyPack.Store} {i : Addr}

theorem rank_eq (t : Bool) : ((input F B).data.tiers t).r = rank t := by cases t <;> rfl

theorem tier_rank (t : Bool) :
    { tierOf F t with m := ((input F B).data.tiers t).r } = tierOf F t := by
  have e : ((input F B).data.tiers t).r = (tierOf F t).m := by
    dsimp only [tierOf]
    rfl
  rw [e]

/-- All three bank obligations at either tier for any row whose graph word agrees with the store. -/
theorem decodes (hS : S.row i.val = rowWord F i.val) :
    Decodes (reader F) (reads F B) S i where
  first := fun x hx => by
    obtain ⟨_,rfl⟩ := payload_iff.mp hx
    have e := RowLeaf.before_eq (tied F B (tierE (edge F i.val))) rfl rfl (row_at F B i hS)
    refine Eq.trans ?_ e.symm
    refine Eq.trans ?_ (before_raw F (tierOf F (tierE (edge F i.val))) i.val)
    change beforeRaw { tierOf F (tierE (edge F i.val)) with
        m := ((input F B).data.tiers (tierE (edge F i.val))).r }
      (payloadOf F i.val) (S.row i.val) = _
    rw [hS,tier_rank B]
  store := fun x hx => by
    obtain ⟨sv,rfl⟩ := payload_iff.mp hx
    have e := RowLeaf.stores_eq (tied F B (tierE (edge F i.val))) rfl (row_at F B i hS)
      (served_header sv).use.2
    refine Eq.trans ?_ e.symm
    exact congrArg (RowLeaf.signed (sizeOf (tierE (edge F i.val))))
      (row_raw F (tierOf F (tierE (edge F i.val))) i.val)
  packing := fun x hx => by
    obtain ⟨_,rfl⟩ := payload_iff.mp hx
    have r := row_raw F (tierOf F (tierE (edge F i.val))) i.val
    change RowLeaf.packed (sizeOf (tierE (edge F i.val))) (lanesOf (tierE (edge F i.val)))
        (rowRaw (tierOf F (tierE (edge F i.val))) (payloadOf F i.val) (useE (edge F i.val))) =
      RowLeaf.signed (sizeOf (tierE (edge F i.val)))
        (rowRaw (tierOf F (tierE (edge F i.val))) (payloadOf F i.val) (useE (edge F i.val)))
    rw [r]
    exact RowLeaf.packed_eq_signed (lanes_fit _) _
      (RowLeaf.slots_len (tierOf F (tierE (edge F i.val))) (rowsOf F) i.val)

/-- **The tie is one comparison with the decoded row, and `served`.** -/
theorem tie_iff (p : Plan) (bank : Entries Payload) : Tie (reader F) bank p S i ↔
    served F i.val = true ∧ bank i = some (fromPlan p S i (payloadOf F i.val)) := by
  constructor
  · rintro ⟨x,hx,hb⟩
    obtain ⟨sv,rfl⟩ := payload_iff.mp hx
    exact ⟨sv,hb⟩
  · exact fun ⟨sv,hb⟩ => ⟨_,payload_iff.mpr ⟨sv,rfl⟩,hb⟩

/-- **No tie with a missing foreign header,** for any bank and whatever the default tier is. -/
theorem tie_missing (p : Plan) (bank : Entries Payload) {s : ℕ} (hs : s < 8)
    (far : 6918 < laneE (edge F i.val) s)
    (h : F.edge.n ≤ rowAt (laneE (edge F i.val) s) ∨
      edge F (rowAt (laneE (edge F i.val) s)) = 0) : ¬ Tie (reader F) bank p S i := by
  intro t
  have sv := ((tie_iff p bank).mp t).1
  have a := present_need_header far ((served_iff.mp sv).2 s hs).2
  rw [header_missing h] at a
  exact Bool.false_ne_true a

theorem tie_own (p : Plan) (sv : served F i.val = true) :
    Tie (reader F) (ownBank F p S) p S i := by
  refine (tie_iff p _).mpr ⟨sv,?_⟩
  unfold ownBank
  rw [payload_iff.mpr ⟨sv,rfl⟩]
  rfl

/-- If the graph word agrees, a passing rowOK gives a passing check on the bank built from these files. -/
theorem own_check (hS : S.row i.val = rowWord F i.val) (ok : rowOK F i.val = true) :
    check (reader F) (ownBank F (source F B).p S) i = true := by
  have sv := rowOK_served ok
  have hd := served_header sv
  exact (check_eq (reader F) (ownBank F (source F B).p S) (reads F B) S (rank_eq B) i
    ⟨hd.use.1,hd.use.2⟩ (by rw [hS]; exact row_small i.val) (tie_own _ sv)
    (decodes B hS)).trans (row_ok F B i hS ok).1

/-- **A production batch of one tier from its rows.** `shared` is a check of the tier, not of
the batch, and it is a premise here. -/
theorem batch (hS : ∀ i : Addr, S.row i.val = rowWord F i.val) (t : Bool)
    (ok : ReadZ.shared (blocks F B) (reads F B) t = true) (xs : List Addr)
    (same : ∀ i ∈ xs, tierE (edge F i.val) = t) (rows : ∀ i ∈ xs, rowOK F i.val = true) :
    batchWord (reads F B) S t xs = true :=
  (batch_rows (reads F B) S t ok xs).mpr fun i hi => by
    have a := (row_ok F B i (hS i) (rows i hi)).1
    rwa [same i hi] at a

variable (K : Bool → TierK)

/-- One window of the consumer from its rows. -/
theorem window (n : F.edge.n ≤ 392348) (sv : Served (input F B) S)
    (hS : ∀ i : Addr, S.row i.val = rowWord F i.val)
    (ck : Checked (blocks F B) K) (ok : ∀ t, ReadZ.shared (blocks F B) (reads F B) t = true)
    {j : ℕ} (hj : j < 384) (rows : ∀ i ∈ span j, rowOK F i.val = true) :
    subwindowWord (reads F B) S K j = true := by
  have rk : rankOK (fun t => (K t).sq.m) = true := (ranks_iff ck).mpr (rank_eq B)
  refine (window_iff (reader F) (ownBank F (source F B).p S) (reads F B) S K ck ok rk sv j
    (fun i hi => ?_) (fun i hi => tie_own _ (rowOK_served (rows i hi)))
    fun i _ => decodes B (hS i)).mpr ⟨hj,fun i hi => own_check B (hS i) (rows i hi)⟩
  exact served_block n (rowOK_served (rows i hi)) B

/-- **All windows from all rows.** Left as premises: the graph masks, the agreement of the graph
store, the constants of the two tiers and the two whole-tier checks. -/
theorem windows (hS : ∀ i : Addr, S.row i.val = rowWord F i.val)
    (masks : Sharded.Complete (input F B) Sharded.mask 96) (sv : Served (input F B) S)
    (ck : Checked (blocks F B) K) (ok : ∀ t, ReadZ.shared (blocks F B) (reads F B) t = true)
    (rows : ∀ i : Addr, rowOK F i.val = true) : GaugeMask.Windows (gaugePacket F B) K :=
  Gauge.windows_bank (gaugePacket F B) K S (reader F) (ownBank F (source F B).p S)
    (canonical F B) masks sv ck ok rfl rfl (fun i => tie_own _ (rowOK_served (rows i)))
    (fun i => decodes B (hS i)) fun i => own_check B (hS i) (rows i)

end Decode
