import Growth1324.Upper.Check.Production.PacketSource

/-! The feature half of `Ready`, and the other arguments of `GaugeMask.Evidence`.

`rowOK` compares a tree row with the packet's features at `e.symm i`. Both read the same table,
and `e` is the fixed numbering, so the only step is `rank (unrank i) = i`. It is proved once and
for any source that shares its rows with the cache. A short row passes this test, since the
two sides are short together. `wide` is the separate length test. -/
namespace Base
open Intake PayTab

/-! ### Any source -/

section
variable (x : Source) (h : x.indexOK = true) (T : TreeCache (Gauge.input (x.gaugePacket h)))

/-- The premise is `rfl` when `T.rows` is the feature table. -/
theorem rows_shared (same : ∀ i : Fin 16796, T.rows.get [] 15 i.val = x.features i)
    (i : Fin 16796) : rowOK (Gauge.input (x.gaugePacket h)) T i = true := by
  refine decide_eq_true ?_
  change T.rows.get [] 15 i.val = x.features (SiteIndex.rank (SiteIndex.unrank i))
  rw [SiteIndex.rankUnrank]
  exact same i

theorem five_shared (same : ∀ i : Fin 16796, T.rows.get [] 15 i.val = x.features i) :
    Five (Gauge.input (x.gaugePacket h)) (rowOK _ T) :=
  (five_iff _ _).mpr (rows_shared x h T same)

/-- With shared rows only the matrix cells of `Ready` are left. -/
theorem ready_shared (same : ∀ i : Fin 16796, T.rows.get [] 15 i.val = x.features i) :
    Ready (Gauge.input (x.gaugePacket h)) T ↔
      ∀ t, SliceGuard.Runs (matOK ((Gauge.input (x.gaugePacket h)).data.tiers t) (T.mats t)) :=
  ⟨Ready.cells,fun c => ⟨five_shared x h T same,c⟩⟩
end

/-! ### The bank -/

variable (B : Bank) (R : RowSide shape)

def cache : TreeCache (input B R) := ⟨B.features,B.mat,B.walks⟩

theorem rows_ok (i : Fin 16796) : rowOK (input B R) (cache B R) i = true :=
  rows_shared _ (index_ok B R) (cache B R) (fun _ => rfl) i

/-- **The feature half of `Ready`, for every bank and every row side.** -/
theorem rows_five : Five (input B R) (rowOK (input B R) (cache B R)) :=
  five_shared _ (index_ok B R) (cache B R) fun _ => rfl

theorem ready_iff : Ready (input B R) (cache B R) ↔
    ∀ t, SliceGuard.Runs (matOK ((input B R).data.tiers t) (B.mat t)) :=
  ready_shared _ (index_ok B R) (cache B R) fun _ => rfl

/-- The length of a feature row. `rowOK` does not test it. -/
def wide (i : ℕ) : Bool := decide ((B.row i).length = 26)

/-- The numerals that the other site checks read are the packet's own. -/
theorem signed_phi (i : Fin 16796) (j : Fin 26) :
    signed (input B R) (cache B R) i j = B.phi i.val j.val := rfl

theorem book_phi (i : Fin 16796) (j : Fin 26) :
    (GlobalCheck.payBook ((sourceWith B R).packet (index_ok B R))).φ i j = B.phi i.val j.val :=
  (sourceWith B R).signed (index_ok B R) i j

/-! ### The statement that is still open

`Goal` is a proposition about one value `gauge B R`. Nothing here proves it. -/

def Goal : Prop :=
  GaugeMask.Evidence (gauge B R) B.constants (cache B R) B.columns B.directory B.cc B.cap B.ns

/-- Its conclusion, through the existing endpoint. -/
theorem goal_endpoint (h : Goal B R) : StanleyWilf.Bound 12 :=
  (GaugeMask.endpoint _ _ _ _ h).1

end Base
