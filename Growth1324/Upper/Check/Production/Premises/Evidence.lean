import Growth1324.Upper.Check.Production.CoefficientFile
import Growth1324.Upper.Check.Production.Premises.Presence

/-! The evidence of the packet from finite checks on its tables.

`Checks` lists what is left. Each field is a check on numbers of `X` or on the one packet
`packet X`. Derived below using the checks and the `Wide` and `Kits` premises are the pins, the seven
reads of a code, the feature half of `Ready`, the graph store, the masks, the tier records, the
zeros of the copy vector, the ranks, the site stage of the walk, and the four premises of the
row bank (`Canonical`, `Tie`, `Decodes` and its check). -/

namespace PacketJoin
open Assembly Sharded PayTab PayOrig Graph.Binding Graph.Binding.KeyPack
open TierWalk (Cursor)

variable {X : Tables}

/-! ### Payment of the codes -/

/-- The tables that the payment of a code reads. -/
noncomputable def book (X : Tables) : PayCheck.Book 16796 :=
  ⟨fun i j => TableCodec.phi X.φ i.val j.val,(bank X).out,(bank X).label,price X,tags X,
    freeGauge X,free X⟩

theorem vector_book (a : ℤ) :
    PayShard.vector (GlobalCheck.payBook (input X).data) a = PayShard.vector (book X) a := by
  have o : (GlobalCheck.payBook (input X).data).out = (bank X).out := rfl
  unfold PayShard.vector
  rw [o]
  rfl

/-- **The seven reads are lookups,** at every word and with no premise. -/
theorem reads (w : Graph.Word) : Reads (input X) (bank X).graph (book X) w :=
  ⟨rfl,fun a _ => vector_book a,rfl,rfl,rfl,rfl,fun _ _ => rfl⟩

/-- Price, tags and gauge of code `i` are entry `i` of their tables. -/
theorem book_code (i : Fin 23714) :
    (book X).h (PayShard.code i) = X.price.get 1 15 i.val ∧
    (book X).tags (PayShard.code i) = X.tags.get [] 15 i.val ∧
    (book X).g (PayShard.code i) = X.freeGauge.get 0 15 i.val :=
  ⟨congrArg (X.price.get 1 15) (Base.codeNo_code i),
    congrArg (X.tags.get [] 15) (Base.codeNo_code i),
    congrArg (X.freeGauge.get 0 15) (Base.codeNo_code i)⟩

/-- **The major columns of the basis are dot products** of the weights and the features, for all
tables. -/
theorem major_dot (t : Bool) (s : Fin 8) (j : Fin (core X t).l) (i : Fin 16796) :
    (basis X t).Y s j i = FreeRound.dot ((basis X t).R s j) ((book X).φ i) := rfl

/-- **The word of label `l`:** the combination of the 26 thin columns. It is not stored. -/
noncomputable def labelWord (X : Tables) (l : ℕ) : PayPack.Cell :=
  PayPack.mix X.columns.thin PayPack.offset X.columns.phiThin ((book X).label l)

/-- The receipt of a label word holds by definition. -/
theorem label_receipt (X : Tables) (l : ℕ) :
    receipt X.columns (labelWord X) (book X) l = true :=
  decide_eq_true rfl

/-- A run over any table `L` of label words is the run of `Checks`, if `L` passes the receipts of
its code. So a module can bind the few words that its codes read. -/
theorem run_words (X : Tables) {L : ℕ → PayPack.Cell} {w : Graph.Word}
    (h : ∀ l ∈ PayShard.expected w, receipt X.columns L (book X) l = true)
    (d : Graph.Binding.Tables) :
    run X.columns L d (book X) w = run X.columns (labelWord X) d (book X) w :=
  (run_labels (C := X.columns) (L := L) (b := book X) (w := w)
    (fun l hl => of_decide_eq_true (h l hl)) d).trans
    (run_labels (C := X.columns) (L := labelWord X) (b := book X) (w := w)
      (fun _ _ => rfl) d).symm

/-- The payment part. -/
theorem paid (walks : ∀ j : Fin 5, window (walkOK (input X) (cache X)) j.val = true)
    (columns : PaySite.pre (input X) (cache X) X.columns = true)
    (base : ∀ j, j < 5 → PayShard.foundation (input X) j = true)
    (runs : ∀ i, run X.columns (labelWord X) (bank X).graph (book X) (PayShard.code i) = true) :
    PaySite.Paid (input X) (cache X) X.columns :=
  ⟨walks,columns,fun j hj => ⟨base j hj⟩,fun i =>
    (code_eq (C := X.columns) (L := labelWord X) (i := i) (reads _)
      fun l _ => label_receipt X l).trans (runs i)⟩

/-! ### Ranges -/

/-- The source job reads the codec's rows and nothing else. -/
theorem sources (t : Bool)
    (h : ∀ z : Fin (16796*8), RowSource.rowCheck (TableCodec.rowOf X.φ (X.tier t).close
      (X.tier t).direct (X.tier t).up (X.tier t).fold (dims t).k (dims t).m z.val) = true) :
    PayBranch.Full (Gauge.bundle (packet X)) (cache X) t .sources := by
  intro j
  refine (window_iff _).mpr ⟨BoundaryParts.live.mp j.isLt,fun i _ => ?_⟩
  exact (congrArg RowSource.rowCheck (PayTab.get_vec _ i)).trans (h i)

/-! ### The walks -/

/-- For each tier the packed constants match its close and upward banks at the given dimensions. -/
def Kits (X : Tables) : Prop :=
  ∀ t, (X.tier t).kit.For (X.tier t).close (X.tier t).up (dims t).k (dims t).m

/-- **The site stage of both walks,** with no test of a site. -/
theorem order (w : Wide X) (k : Kits X) (t : Bool) :
    TierWalk.SiteOrder (input X) t fun i => closeWord X t i.val :=
  CloseRule.site_order (CloseRule.sheet_reads (Decode.sheet X.files t (restTier X t)) X.φ
    (X.tier t).close (X.tier t).direct (X.tier t).up (X.tier t).fold (X.tier t).offsets
    (X.tier t).mask (X.tier t).blank (X.tier t).root (closeWord X t) (Decode.shape_valid t))
    (w t) (k t) fun _ _ => rfl

/-- Windows of the walk. -/
def steps (X : Tables) : ℕ := (X.stateCount + (X.cap-1)) / X.cap

theorem chain_from {x : Input} {t : Bool} {N cap W : ℕ} {S : Fin x.data.n → ℕ}
    (o : TierWalk.SiteOrder x t S) (c : ℕ → Cursor) (last : c W = []) (size : N ≤ W*cap)
    (step : ∀ j, j < W → TierWalk.lightWindow x t N cap j (c j) = some (c (j+1))) :
    ∀ n j, j+n = W → TierWalk.Chain x t N cap j (c j)
  | 0, j, e => by
    obtain rfl : j = W := e
    rw [last]
    exact .done size
  | n+1, j, e => .link ((TierWalk.ticket_light o).mpr (step j (by omega)))
      (chain_from o c last size step n (j+1) (by omega))

/-- A walk from its light windows. `c` holds the stack before each window. -/
theorem chain (w : Wide X) (k : Kits X) (pos : 0 < X.cap) (t : Bool) (c : ℕ → Cursor)
    (first : c 0 = TierWalk.startStack (input X) t) (last : c (steps X) = [])
    (step : ∀ j, j < steps X →
      TierWalk.lightWindow (input X) t X.stateCount X.cap j (c j) = some (c (j+1))) :
    TierWalk.Chain (input X) t (bank X).dir.size (bank X).cap 0
      (TierWalk.startStack (input X) t) := by
  have size : X.stateCount ≤ steps X * X.cap := by
    have d := Nat.div_add_mod (X.stateCount + (X.cap-1)) X.cap
    have m := Nat.mod_lt (X.stateCount + (X.cap-1)) pos
    rw [steps,Nat.mul_comm]
    omega
  rw [← first]
  exact chain_from (order w k t) c last size step (steps X) 0 (Nat.zero_add _)

/-! ### What is left -/

/-- **What the packet needs,** one field for each finite check. `c` are the stacks between the
windows of each walk. `Wide` and `Kits` are separate arguments below, since they are proved for
the real banks. -/
structure Checks (X : Tables) (c : Bool → ℕ → Cursor) : Prop where
  /-- Bound the edge file length. The following `rows` field checks each of the 392348 rows. -/
  size : X.files.edge.n ≤ 392348
  rows : ∀ b, b < 392348 → Decode.rowOK X.files b = true
  /-- The keys, 128 pieces. -/
  keys : ∀ j, j < 128 → shardOK (keyOK (bank X).graph) j = true
  /-- The seeds, 6 windows. -/
  seed : ∀ j, j < 6 → window (fun i => PayShard.seedAt (bank X).graph (bank X).plan
    (PayShard.code i)) j = true
  /-- The contour chunks. -/
  path : ContourParts.Receipts (bank X).book X.tree (dir X) X.cc X.ns
  pos : 0 < X.cap
  /-- 27840 fine and 7360 coarse cells. The other half of `Ready` is proved. -/
  cells : Cells X
  /-- Production walks at 16796 states, 5 windows. -/
  walks : ∀ j : Fin 5, window (walkOK (input X) (cache X)) j.val = true
  /-- The 78 columns, 52 of features and 26 of free gaps, the two unit words and the count. -/
  columns : PaySite.pre (input X) (cache X) X.columns = true
  /-- The test `foundation`, 5 windows. -/
  base : ∀ j, j < 5 → PayShard.foundation (input X) j = true
  /-- One run for each of 23714 codes. The label words are combinations of the thin columns by definition. -/
  runs : ∀ i, run X.columns (labelWord X) (bank X).graph (book X) (PayShard.code i) = true
  /-- The 2 headers. The zeros of the copy vector are proved. -/
  header : ∀ t, (head X t).check (bank X).book = true
  /-- The sites, 5 windows. -/
  sites : ∀ j : Fin 5, window (bank X).siteOK j.val = true
  /-- One basis. Both tiers read the same numbers. -/
  packed : ∀ t, BasisZ.check (basis X t) X.columns = true
  /-- 5 windows for each tier, over one basis. -/
  extra : ∀ t, ∀ j : Fin 5,
    window (ExtraZ.siteOK SiteIndex.numbering (q X) (basis X t) 40) j.val = true
  /-- One run for each window of each job. -/
  ranges : ∀ t j, ∀ k, k < BoundaryParts.count
    (RowSource.extent (Gauge.bundle (packet X)) t j) →
      PayBranch.run (Gauge.bundle (packet X)) (cache X) t j k = true
  /-- The light windows of both walks. -/
  first : ∀ t, c t 0 = TierWalk.startStack (input X) t
  last : ∀ t, c t (steps X) = []
  step : ∀ t j, j < steps X →
    TierWalk.lightWindow (input X) t X.stateCount X.cap j (c t j) = some (c t (j+1))
  /-- One test a tier. -/
  sides : ∀ t, (side X t).check (basis X t) (policy t) = true
  /-- The layout of the copies. -/
  copy : CopyZ.ready (copyLayout X) = true
  /-- The destinations, 96 windows. -/
  destinations : ∀ j, j < 96 → window (bank X).destination j = true
  /-- The labels, 2 windows. -/
  labels : ∀ j, j < 2 → window (bank X).tag j = true

/-- The mask half of the graph checks, from the row tests. -/
theorem raw_masks (h : Stored X) (j : ℕ) (hj : j < 96) :
    Mask.part (bank X).graph (bank X).plan false j = true := by
  rw [← (graph_pins h).part]
  have all : Mask.blocksOK (packet X).d (packet X).p false = true :=
    Mask.blocks_iff.mpr fun b hb => masks_row h b hb
  rw [Mask.blocksOK,List.all_eq_true] at all
  exact all j (List.mem_range.mpr hj)

theorem copy_zeros (X : Tables) (j : Fin 26) (a : j ≠ 0) (b : j.val < 20) :
    (copyLayout X).V j = 0 := by
  change Decode.two 64 (Decode.embed X.files 32112 j.val) = 0
  have e : Decode.embed X.files 32112 j.val = 0 := by
    unfold Decode.embed
    have z : Nat.beq j.val 0 = false :=
      Bool.eq_false_iff.mpr fun h => a (Fin.ext (Nat.eq_of_beq_eq_true h))
    rw [z,(Nat.blt_eq.mpr b : Nat.blt j.val 20 = true)]
    rfl
  rw [e]
  decide

variable {c : Bool → ℕ → Cursor}

/-- The eleven raw groups. -/
theorem raw (k : Checks X c) : RawJoin.Raw (bank X) where
  path := k.path
  pos := k.pos
  ready := raw_ready k.cells
  fixed := ⟨k.header,copy_zeros X⟩
  sites := k.sites
  packed := k.packed
  extra := k.extra
  seed := k.seed
  keys := k.keys
  masks := raw_masks (.of_rows k.size k.rows)
  work := ⟨k.sides,Bool.and_eq_true_iff.mpr ⟨k.copy,decide_eq_true fun _ => le_rfl⟩,
    fun _ => decide_eq_true rfl,k.destinations,k.labels⟩

/-- **All row windows.** The four premises of the bank interface are discharged by the decoder. -/
theorem windows (w : Wide X) (k : Checks X c) : GaugeMask.Windows (packet X) (record X) := by
  have s : Stored X := .of_rows k.size k.rows
  have p := pins w s
  have r := raw k
  exact Decode.windows (rest X) (record X) (fun i => graph_word X i.val) (p.masks r.masks)
    (BatchZ.served_joint p.graph.agree) (p.records r.work.records)
    (fun t => (p.sides t).trans (r.work.sides t)) fun i => k.rows i.val i.isLt

/-- **The evidence of the one packet from the listed checks.** -/
theorem evidence (w : Wide X) (g : Kits X) (k : Checks X c) :
    GaugeMask.Evidence (packet X) (record X) (cache X) X.columns (dir X) X.cc X.cap X.ns :=
  RawJoin.evidence_of_raw (pins w (.of_rows k.size k.rows)) (raw k)
    ⟨paid k.walks k.columns k.base k.runs,fun t j i => k.ranges t j i.val i.isLt,
      fun t => chain w g k.pos t (c t) (k.first t) (k.last t) (k.step t),
      (windows w k).valid⟩

/-- The conclusion of the upper bound, under the listed checks. -/
theorem bound (w : Wide X) (g : Kits X) (k : Checks X c) : StanleyWilf.Bound 12 :=
  (GaugeMask.endpoint _ _ _ _ (evidence w g k)).1

/-- The key pieces from the joined scan, which reads the decoded graph words. -/
theorem keys_of_scan (X : Tables) {ps : List Piece} {ys : List ℕ} {N : ℕ}
    (meets : chainJ 0 ps 520198 N = true)
    (scan : ∀ y, y ∈ ps → joinScan (joint X) (Decode.labcAt X.files) y.start y.plan = some y.own)
    (sum : N + ys.length = 392348) (up : rising 0 ys = true)
    (extra : ys.all (restOK (joint X) (bank X).plan) = true) :
    ∀ j, j < 128 → shardOK (keyOK (bank X).graph) j = true :=
  (RawJoin.graph_of_scan (bank X) meets scan sum up extra).1

/-! ### Presence

`Checks.rows` already requires `Decode.served`. The tests below add storage checks. `evidence` does not take
them, so a run has to supply them in its own right. -/

/-- The header counts `n` fields, and a leaf exists for every part that holds one of them. The
records in a leaf are not looked at. -/
def bankHere (b : TableCodec.Bank) (n : ℕ) : Bool :=
  decide (b.total = n ∧ 0 < b.per) &&
    (List.range ((n-1) / b.per + 1)).all fun p => Base.here b.parts b.depth p

/-- All chunks of the file `fileOf n per d parts` are stored. -/
def fileHere (n per d : ℕ) (parts : Tab ℕ) : Bool :=
  decide (0 < per) && (List.range ((n-1) / per + 1)).all fun p => Base.here parts d p

/-- The chunk trees of the ten record files. -/
structure Trees where
  edge : Tab ℕ
  gauge : Tab ℕ
  start : Tab ℕ
  out : Tab ℕ
  cstart : Tab ℕ
  copy : Tab ℕ
  label : Tab ℕ
  labc : Tab ℕ
  maps : Tab ℕ
  owner : Tab ℕ

/-- **The fixed form of the record files:** records, records in a chunk, height of the tree. A
witness for `Present.files` must also give the owner file and establish `T.here`. -/
def Trees.files (T : Trees) : Decode.Files where
  edge := fileOf 392348 256 11 T.edge
  gauge := fileOf 392348 1024 9 T.gauge
  start := fileOf 392349 2048 8 T.start
  out := fileOf 1043642 64 14 T.out
  cstart := fileOf 392349 2048 8 T.cstart
  copy := fileOf 74685 64 11 T.copy
  label := fileOf 6918 64 7 T.label
  labc := fileOf 6919 2048 2 T.labc
  maps := fileOf 43196 1024 6 T.maps

/-- One owner of 4 bytes for each row. -/
def Trees.owners (T : Trees) : Decode.File := fileOf 392348 2048 8 T.owner

/-- Every chunk of the ten files is stored. -/
def Trees.here (T : Trees) : Bool :=
  fileHere 392348 256 11 T.edge && (fileHere 392348 1024 9 T.gauge &&
    (fileHere 392349 2048 8 T.start && (fileHere 1043642 64 14 T.out &&
      (fileHere 392349 2048 8 T.cstart && (fileHere 74685 64 11 T.copy &&
        (fileHere 6918 64 7 T.label && (fileHere 6919 2048 2 T.labc &&
          (fileHere 43196 1024 6 T.maps && fileHere 392348 2048 8 T.owner))))))))

structure Present (X : Tables) : Prop where
  /-- The ten record files in their fixed form, with every chunk. -/
  files : ∃ T : Trees, X.files = T.files ∧ X.owner = T.owners ∧ T.here = true
  /-- Output and copy records follow the two indexes without a gap. -/
  law : ∀ b, b < 392348 → Decode.law X.files b = true
  ends : Decode.ends X.files = true
  /-- All 16796 rows of 26 features. -/
  features : featuresHere X.φ = true
  /-- The stored walk of each state under its own key. -/
  walks : ∀ i, walkHere X.walks 15 i = true
  codes : ∀ i, i < 23714 →
    (Base.here X.price 15 i && (Base.here X.tags 15 i && Base.here X.freeGauge 15 i)) = true
  states : ∀ i, i < X.stateCount →
    (Base.here X.stateWord 15 i && decide ((X.stateNode.get [] 15 i).length = 11)) = true
  /-- The header of the close bank counts its records, and its leaves exist. `bankHere` does not
  look at the records, here and in the next three fields. -/
  close : ∀ t, bankHere (X.tier t).close ((dims t).m*(8*(dims t).k)) = true
  up : ∀ t, bankHere (X.tier t).up 56 = true
  direct : ∀ t, bankHere (X.tier t).direct ((dims t).m*(8*(dims t).k)) = true
  fold : ∀ t, bankHere (X.tier t).fold (16796*8*(2*(dims t).m+1)) = true
  weights : ∀ t p, p < (dims t).m*(8*(dims t).k) →
    Base.here (X.tier t).weights (Nat.log2 ((dims t).m*(8*(dims t).k))+1) p = true

end PacketJoin
