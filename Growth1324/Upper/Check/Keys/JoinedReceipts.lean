import Growth1324.Upper.Check.Keys.RowCoverage

/-! The joined receipts in place of the key check (`Graph.Binding.check`) and the graph row
check (`Mask.blocksOK`) in `slim`. `hd` and `ht` are the premises of `accept_slim`,
unchanged. Two facts are new. `Linked` says that the plan reads its masks from the row words.
It holds by `rfl` for `Joint.plan`. `loose` says that the packet does not ask for the
optional order test `a < b` on rows. `loosen_accept` shows that no accepted packet needs that
test. -/
namespace GlobalCheck
open Graph.Binding Graph.Binding.KeyPack Folded.Order

/-- The same packet without the optional order test of the graph row check. -/
def loosen (s : Packet) : Packet := { s with strict := false }

theorem block_loosen {d : Tables} {p : Graph.Binding.Mask.Plan} {strict : Bool} {b : ℕ}
    (h : Mask.blockOK d p strict b = true) : Mask.blockOK d p false b = true := by
  unfold Mask.blockOK at h ⊢
  cases e : fetchRow d b with
  | none =>
    rw [e] at h
    exact absurd h Bool.false_ne_true
  | some row =>
    rw [e] at h
    obtain ⟨u,all⟩ := Bool.and_eq_true_iff.mp h
    refine Bool.and_eq_true_iff.mpr ⟨u,List.all_eq_true.mpr fun z hz => ?_⟩
    have q := List.all_eq_true.mp all z hz
    unfold Mask.slotOK at q ⊢
    exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp q).1,
      decide_eq_true fun h => absurd h Bool.false_ne_true⟩

/-- `strict` occurs in the graph row check only, and that check is weaker without it. -/
theorem loosen_accept {s : Packet} (ok : accept s = true) : accept (loosen s) = true := by
  obtain ⟨keys,starts,rows⟩ := Mask.split_checks (graph s ok)
  have soft : Mask.blocksOK s.d s.p false = true :=
    Mask.blocks_iff.mpr fun b hb => block_loosen (Mask.blocks_iff.mp rows b hb)
  have left := (Bool.and_eq_true_iff.mp ok).1
  have last := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).2
  have mid : Mask.verify s.d s.p false = true :=
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨keys,starts⟩,soft⟩
  exact Bool.and_eq_true_iff.mpr ⟨left,Bool.and_eq_true_iff.mpr ⟨mid,last⟩⟩

/-- `slim` from joined receipts. The graph row check has its own receipt just for unused rows. -/
theorem join_parts {s : Packet} {J : Joint} {f : Skel} {cs : List ℕ} {ps : List Piece}
    {ys : List ℕ} {N : ℕ} (link : Linked s.p J) (loose : s.strict = false)
    (pay : PayCheck.check s.e s.q (packed J.store) (payBook s) = true)
    (tree : ContourBinding.slimAccept (raw s) (prices s) f = true)
    (meets : chainJ 0 ps 520198 N = true)
    (keys : ∀ x, x ∈ ps → joinScan J s.p.labc x.start x.plan = some x.own)
    (sum : N + ys.length = 392348) (up : rising 0 ys = true)
    (extra : ys.all (restOK J s.p) = true)
    (seeds : Mask.seeds (packed J.store) s.p = true)
    (rest : localOK (swap s (packed J.store)) = true) : slim s J.store f cs = true := by
  obtain ⟨graph,rows⟩ := join_checks link meets keys sum up extra
  have scan : gridKeys J.store cs = true := (gridKeys_iff J.store cs).mpr graph
  have blocks : Mask.blocksOK (packed J.store) s.p s.strict = true := by
    rw [packed_eq,loose]
    exact rows
  simp only [slim,pay,tree,scan,seeds,blocks,rest,Bool.and_self]

/-- The unchanged global Boolean, with the premises of `accept_slim`. -/
theorem join_accept {s : Packet} {J : Joint} {f : Skel} {ps : List Piece}
    {ys : List ℕ} {N : ℕ} (hd : Agree s.d (tables J.store)) (ht : s.tree = fillTree (book s) f)
    (link : Linked s.p J) (loose : s.strict = false)
    (pay : PayCheck.check s.e s.q (packed J.store) (payBook s) = true)
    (tree : ContourBinding.slimAccept (raw s) (prices s) f = true)
    (meets : chainJ 0 ps 520198 N = true)
    (keys : ∀ x, x ∈ ps → joinScan J s.p.labc x.start x.plan = some x.own)
    (sum : N + ys.length = 392348) (up : rising 0 ys = true)
    (extra : ys.all (restOK J s.p) = true)
    (seeds : Mask.seeds (packed J.store) s.p = true)
    (rest : localOK (swap s (packed J.store)) = true) : accept s = true :=
  slim_sound (cs := []) hd ht
    (join_parts link loose pay tree meets keys sum up extra seeds rest)

end GlobalCheck

namespace Sharded
open Graph.Binding Graph.Binding.KeyPack

/-- The 128 key receipts and the 96 mask receipts of the existing interface, together. -/
theorem join_receipts (x : Input) (J : Joint) (h : Agree x.data.d (tables J.store))
    {ps : List Piece} {ys : List ℕ} {N : ℕ} (link : Linked x.data.p J)
    (loose : x.data.strict = false) (meets : chainJ 0 ps 520198 N = true)
    (keys : ∀ y, y ∈ ps → joinScan J x.data.p.labc y.start y.plan = some y.own)
    (sum : N + ys.length = 392348) (up : rising 0 ys = true)
    (extra : ys.all (restOK J x.data.p) = true) :
    Complete x key 128 ∧ Complete x mask 96 := by
  obtain ⟨graph,rows⟩ := join_checks link meets keys sum up extra
  constructor
  · intro j hj
    have all : allShards (keyOK (tables J.store)) = true := graph
    constructor
    change shardOK (keyOK x.data.d) j = true
    rw [h.keyOK_eq]
    exact List.all_eq_true.mp all j (List.mem_range.mpr hj)
  · intro j hj
    constructor
    change Mask.part x.data.d x.data.p x.data.strict j = true
    rw [h.part_eq,loose]
    exact List.all_eq_true.mp rows j (List.mem_range.mpr hj)

end Sharded
