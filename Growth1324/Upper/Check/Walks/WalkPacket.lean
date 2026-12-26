import Growth1324.Upper.Check.Walks.WalkFeatures
import Growth1324.Upper.Check.Rows.Tables.BoundFromRows

namespace PayWalk
open Sharded GlobalCheck PayPack RowSource StanleyWilf Filter Topology

/- The producer chooses coordinates before constructing any dependent receipts. -/
structure Numbered where
  q : ExactGap.Weights
  gauge : Contour.State → ℕ
  features : Contour.Site → List ℕ
  tree : Folded.Order.Tree
  h : Graph.Word → ℤ
  out : ℕ → ℕ → FreeRound.Vec
  label : ℕ → FreeRound.Vec
  tags : Graph.Word → List ℕ
  freeGauge : Graph.Word → ℤ
  free : FreeRound.MapF
  d : Graph.Binding.Tables
  p : Graph.Binding.Mask.Plan
  strict : Bool
  u : Assembly.CopiesInt
  decks : Bool → Deck 16796
  rows : (i : Fin 392348) → Assembly.Block (tier (decks (p.coarse i.val)))
  policy : Bool → Coefficient.Policy
  expansion : (t : Bool) → Coefficient.Expansion (tier (decks t))
  transfer : Coefficient.Transfer 16796

def bundle (a : Numbered) : Bundle :=
  ⟨16796,SiteIndex.numbering,a.q,a.gauge,a.features,a.tree,a.h,a.out,a.label,a.tags,a.freeGauge,
    a.free,a.d,a.p,a.strict,a.u,a.decks,a.rows,a.policy,a.expansion,a.transfer⟩

theorem numbered (a : Numbered) (s : Contour.Site) :
    (input (bundle a)).data.e = SiteIndex.numbering ∧
    Scan.init (bundle a).e (SiteIndex.rank s) = Contour.enter s := by
  refine ⟨rfl,?_⟩
  change Contour.enter (SiteIndex.unrank (SiteIndex.rank s)) = _
  rw [SiteIndex.unrankRank]

theorem signed (a : Numbered) (v : Hoist.Cache (input (bundle a)))
    (hv : Hoist.Receipts (input (bundle a)) v) (s : Contour.Site) (j : Fin 26) :
    Hoist.signed v.values (SiteIndex.rank s) j =
      ((a.features s)[j.val]?.getD 0 : ℤ) - 2^42 := by
  rw [phi_eq _ _ hv]
  change ((a.features (SiteIndex.unrank (SiteIndex.rank s)))[j.val]?.getD 0 : ℤ) - 2^42 = _
  rw [SiteIndex.unrankRank]

structure Payment (x : Input) (c : Hoist.Cache x) (W : Table x.data.n) (C : Columns) : Prop where
  source : Source x c W C
  base : Complete x PayShard.foundation 5
  codes : ∀ i, checkAt C x i = true

variable (x : Input) (c : Hoist.Cache x) (W : Table x.data.n) (C : Columns)

theorem pass_iff (hc : Hoist.Receipts x c) :
    Payment x c W C ↔ Full x W ∧ Pass x C := by
  have width := (sizes x).1
  rw [Pass,width]
  constructor
  · intro h
    obtain ⟨hw,hs⟩ := (source_iff x c W C hc).mp h.source
    exact ⟨hw,hs,h.base,h.codes⟩
  rintro ⟨hw,hs,hb,ha⟩
  exact ⟨(source_iff x c W C hc).mpr ⟨hw,hs⟩,hb,ha⟩

theorem payment_iff (hc : Hoist.Receipts x c) :
    Payment x c W C ↔ Full x W ∧ Checked x C ∧ (∀ i, spaceAt C x i = true) ∧
      PayCheck.check x.data.e x.data.q x.data.d (payBook x.data) = true := by
  rw [pass_iff x c W C hc,passIff]

theorem exact_payment (hc : Hoist.Receipts x c) :
    (∃ V, Payment x c V C) ↔ Pass x C :=
  ⟨fun ⟨V,h⟩ => ((pass_iff x c V C hc).mp h).2,
    fun h => ⟨model x,(pass_iff x c _ C hc).mpr ⟨(full_iff x _).mpr rfl,h⟩⟩⟩

variable (b : Bundle) (v : Hoist.Cache (input b)) (T : Table b.n)
  {d : ContourParts.Directory} {cc cap : ℕ} {ns : List ℕ}

theorem endpoint (r : ContourParts.PacketReceipts (input b) d cc ns) (pos : 0 < cap)
    (h : Hoist.Receipts (input b) v) (tiers : Receipts b v d cap)
    (pay : Payment (input b) v T C) (seed : Complete (input b) PayShard.starts 6)
    (keys : Complete (input b) key 128) (masks : Complete (input b) mask 96)
    (rows : Complete (input b) block 96) (copies : Complete (input b) dest 96)
    (tags : Complete (input b) label 2) :
    Bound 12 ∧ (∃ L : ℝ, Tendsto root atTop (𝓝 L) ∧ (∀ m : ℕ, 0 < m → root m ≤ L) ∧
      L ≤ 11999/1000) := by
  have paid := ((payment_iff (input b) v T C h).mp pay).2.2.2
  have seeds := (PayShard.seedIff (input b)).mp seed
  apply RowSource.endpoint b v r pos h tiers _ _ keys masks rows copies tags
  · exact paid
  exact seeds

end PayWalk
