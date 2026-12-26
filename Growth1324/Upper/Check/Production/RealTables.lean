import Growth1324.Upper.Check.Production.CoefficientFile
import Growth1324.Upper.Check.Production.Premises.Evidence
import Growth1324.Upper.Check.Contours.Close.TierOrders

/-! The packet over the real tables that this tree holds.

`real Y` takes the features, the close and upward banks with their constants, and the
coefficient file from checked bytes. Every other table comes from `Y`, an explicit argument.
So a table that is still missing is a visible input and not a silent zero.

Two results stand side by side. `real_bound` needs `Checks`. `real_present` needs `Missing`, the
part of `Present` supplied separately. Each result uses its own premises. -/

namespace PacketJoin
open Assembly

/-! ### The real part of the tables -/

noncomputable def realTier (t : Bool) (y : TierTables) : TierTables :=
  { y with
    close := cond t _root_.Tables.coarseClose _root_.Tables.fineClose
    up := cond t _root_.Tables.coarseUp _root_.Tables.fineUp
    kit := cond t _root_.Tables.coarseKit _root_.Tables.fineKit }

noncomputable def real (Y : Tables) : Tables :=
  { Y with
    files := { Y.files with maps := mapsFile }
    φ := _root_.Tables.phi
    tier := fun t => realTier t (Y.tier t) }

variable (Y : Tables)

/-- **Both side premises of `evidence` hold for the real banks.** -/
theorem real_wide : Wide (real Y) := fun t => by
  cases t
  · exact _root_.Tables.fineWidths
  · exact _root_.Tables.coarseWidths

theorem real_kits : Kits (real Y) := fun t => by
  cases t
  · exact _root_.Tables.fine_for
  · exact _root_.Tables.coarse_for

/-- The two site theorems of the close receipts apply to the packet as it is. -/
theorem fine_applies : TierWalk.SiteOrder (input (real Y)) false fun i =>
    CloseRule.rule _root_.Tables.fineKit _root_.Tables.phi i.val :=
  _root_.Tables.fine_order rfl rfl (Decode.shape_valid false)
    (Decode.sheet (real Y).files false (restTier (real Y) false)) _ _ _ _ _ _ rfl

theorem coarse_applies : TierWalk.SiteOrder (input (real Y)) true fun i =>
    CloseRule.rule _root_.Tables.coarseKit _root_.Tables.phi i.val :=
  _root_.Tables.coarse_order rfl rfl (Decode.shape_valid true)
    (Decode.sheet (real Y).files true (restTier (real Y) true)) _ _ _ _ _ _ rfl

/-- **All 436696 real features are stored.** -/
theorem real_features : featuresHere (real Y).φ = true := by
  change featuresHere _root_.Tables.phi = true
  decide +kernel

/-! ### One copy of the upward coefficients -/

/-- The upward bank of each tier is the table `V` of the coefficient file. -/
noncomputable def upSame (t : Bool) : Bool :=
  (List.range 56).all fun i =>
    decide ((cond t _root_.Tables.coarseUp _root_.Tables.fineUp).int i =
      Decode.two 64 (mapsFile.get 8 (Decode.mapV t + i)))

theorem up_same (t : Bool) {i : ℕ} (hi : i < 56) :
    ((real Y).tier t).up.int i = Decode.mapZ (real Y).files (Decode.mapV t + i) := by
  have all : ∀ t, upSame t = true := by
    intro t
    cases t <;> decide +kernel
  have h := List.all_eq_true.mp (all t) i (List.mem_range.mpr hi)
  exact of_decide_eq_true h

/-! ### Equal lanes -/

theorem rim_value : RawJoin.rim.val = 16787 := by decide +kernel

theorem lanes_differ :
    Packed.rd 60 .nearest (TableCodec.dotAt _root_.Tables.phi _root_.Tables.fineClose 20 16787 0 0) ≠
      Packed.rd 60 .nearest (TableCodec.dotAt _root_.Tables.phi _root_.Tables.fineClose 20 16787 0 1) := by
  decide +kernel

/-- **`EqualLanes` is false for the real banks,** whatever the other tables hold. The
transported packet of the raw interface, which has one near value for all lanes, is not the
real one. `packet` needs no such premise. -/
theorem no_equal_lanes (n : Bool → Fin 8 → ℤ) : ¬ RawJoin.EqualLanes (bank (real Y)) n := by
  intro h
  have a := h false ⟨0,(by decide : 0 < 174)⟩ 0
  have b := h false ⟨1,(by decide : 1 < 174)⟩ 0
  refine lanes_differ ?_
  have e : ∀ l, Packed.rd 60 .nearest (TableCodec.dotAt _root_.Tables.phi
      _root_.Tables.fineClose 20 RawJoin.rim.val 0 l) = Packed.rd 60 .nearest
        (TableCodec.dotAt _root_.Tables.phi _root_.Tables.fineClose 20 16787 0 l) := by
    intro l
    rw [rim_value]
  exact (e 0).symm.trans ((a.trans b.symm).trans (e 1))

/-! ### The real packet -/

variable {Y} {c : Bool → ℕ → TierWalk.Cursor}

/-- **The evidence of the one packet over the real banks.** `Checks` is the only premise. -/
theorem real_evidence (k : Checks (real Y) c) :
    GaugeMask.Evidence (packet (real Y)) (record (real Y)) (cache (real Y)) Y.columns
      (dir (real Y)) Y.cc Y.cap Y.ns :=
  evidence (real_wide Y) (real_kits Y) k

theorem real_bound (k : Checks (real Y) c) : StanleyWilf.Bound 12 :=
  bound (real_wide Y) (real_kits Y) k

/-- The seven reads and `Ready` of the same packet. -/
theorem real_reads (w : Graph.Word) :
    PayOrig.Reads (input (real Y)) (bank (real Y)).graph (book (real Y)) w := reads w

theorem real_ready (h : Cells (real Y)) : PayTab.Ready (input (real Y)) (cache (real Y)) :=
  ready h

/-! ### Presence of the real tables -/

/-- All 43 chunks of the coefficient file are stored. -/
theorem maps_here : fileHere 43196 1024 6 mapsTree = true := by decide +kernel

/-- Replace `maps` in the nine decoded files by the stored tree. The separate owner file lies outside this equality. -/
theorem real_files (T : Trees) (e : Y.files = T.files) :
    (real Y).files = ({ T with maps := mapsTree } : Trees).files := by
  have h := congrArg (fun F : Decode.Files => ({ F with maps := mapsFile } : Decode.Files)) e
  exact h

/-- The header of each close bank counts its records, and its leaf exists. That no record is
blank is proved apart, in `ClosePresence.fine_records` and `ClosePresence.coarse_records`. -/
theorem close_here : ∀ t, bankHere (cond t _root_.Tables.coarseClose _root_.Tables.fineClose)
    ((dims t).m*(8*(dims t).k)) = true := by
  intro t
  cases t <;> decide +kernel

theorem up_here : ∀ t, bankHere (cond t _root_.Tables.coarseUp _root_.Tables.fineUp) 56 = true := by
  intro t
  cases t <;> decide +kernel

/-- **What the tables that are still arguments have to supply.** The features, the close and
upward banks are handled separately. The joint file witness still covers `maps`. -/
structure Missing (Y : Tables) : Prop where
  files : ∃ T : Trees, (real Y).files = T.files ∧ Y.owner = T.owners ∧ T.here = true
  law : ∀ b, b < 392348 → Decode.law (real Y).files b = true
  ends : Decode.ends (real Y).files = true
  walks : ∀ i, walkHere Y.walks 15 i = true
  codes : ∀ i, i < 23714 →
    (Base.here Y.price 15 i && (Base.here Y.tags 15 i && Base.here Y.freeGauge 15 i)) = true
  states : ∀ i, i < Y.stateCount →
    (Base.here Y.stateWord 15 i && decide ((Y.stateNode.get [] 15 i).length = 11)) = true
  direct : ∀ t, bankHere (Y.tier t).direct ((dims t).m*(8*(dims t).k)) = true
  fold : ∀ t, bankHere (Y.tier t).fold (16796*8*(2*(dims t).m+1)) = true
  weights : ∀ t p, p < (dims t).m*(8*(dims t).k) →
    Base.here (Y.tier t).weights (Nat.log2 ((dims t).m*(8*(dims t).k))+1) p = true

/-- **Presence of the real packet,** a statement of its own next to the bound. -/
theorem real_present (m : Missing Y) : Present (real Y) where
  files := m.files
  law := m.law
  ends := m.ends
  features := real_features Y
  walks := m.walks
  codes := m.codes
  states := m.states
  close := close_here
  up := up_here
  direct := m.direct
  fold := m.fold
  weights := m.weights

end PacketJoin
