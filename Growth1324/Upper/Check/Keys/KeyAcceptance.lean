import Growth1324.Upper.Check.Packet.Packet
import Growth1324.Upper.Keys.Scan.RankTables
import Growth1324.Upper.Check.Keys.PackedPacket
import Growth1324.Upper.Check.Contours.Rows.StateTree
import Growth1324.Upper.Check.Contours.Close.CloseFields

/-! The global Boolean with packed tables, the canonical scan of the key check
(`Graph.Binding.check`) and a filled tree. `slim` is executable. It reads the graph
tables only through one `Store`, scans the canonical cover of bare ranks and octets,
and takes its rank arithmetic from the five numerals of `grid`. `accept_slim` is an
equality of Booleans with the unchanged `accept`, so it covers rejected packets
too. -/
namespace Graph.Binding.KeyPack

/-- The packed tables with memoized block reads. -/
def packed (S : Store) : Tables := tablesM grid.memo S

theorem packed_eq (S : Store) : packed S = tables S := tablesM_eq grid_ok.memo_ok S

/-- One piece of the key check. A production shard is `gridScan S a p = true` for a
literal start `a` and a literal plan `p`. -/
def gridScan (S : Store) (a : Nat) (p : List Tile.Run) : Bool :=
  Tile.scan (operandsM grid.memo) (withinM grid.memo) S a p

theorem gridScan_eq (S : Store) (a : Nat) (p : List Tile.Run) :
    gridScan S a p = Tile.scan operands within S a p := by
  rw [gridScan,operandsM_eq grid_ok.memo_ok,withinM_eq grid_ok.memo_ok]

/-- The canonical scan for any list of cuts. Its runs span 520198 ranks in all,
including the bare ranks after the last octet. -/
def gridKeys (S : Store) (cs : List Nat) : Bool :=
  (Tile.pieces cs 0 Tile.canon).all fun x => gridScan S x.1 x.2

theorem gridKeys_iff (S : Store) (cs : List Nat) :
    gridKeys S cs = true ↔ check (tables S) = true := by
  rw [gridKeys,List.all_eq_true]
  exact grid_scan cs

theorem gridKeys_eq (S : Store) (cs : List Nat) : gridKeys S cs = check (tables S) :=
  Bool.eq_iff_iff.mpr (gridKeys_iff S cs)

/-! ### Literal pieces

A shard statement should not unfold `canon`. `chained` checks that literal pieces meet
and end at a given rank. Coverage then follows from the scans themselves. -/

def chained : Nat → List (Nat × List Tile.Run) → Nat → Bool
  | a, [], b => Nat.beq a b
  | a, x::xs, b => Nat.beq x.1 a && chained (a + Tile.extent x.2) xs b

theorem chain_span {S : Store} {ps : List (Nat × List Tile.Run)} {a b : Nat}
    (h : chained a ps b = true) (le : b ≤ 520198)
    (ok : ∀ x, x ∈ ps → gridScan S x.1 x.2 = true) : a ≤ b ∧ Span S a b := by
  induction ps generalizing a with
  | nil =>
    have e : a = b := Nat.eq_of_beq_eq_true h
    subst e
    exact ⟨Nat.le_refl _,fun i l u => absurd u (Nat.not_lt.mpr l)⟩
  | cons x xs ih =>
    rw [chained,Bool.and_eq_true] at h
    obtain ⟨h0,h1⟩ := h
    have e : x.1 = a := Nat.eq_of_beq_eq_true h0
    obtain ⟨up,rest⟩ := ih h1 fun y hy => ok y (List.mem_cons_of_mem _ hy)
    have run := ok x List.mem_cons_self
    rw [gridScan_eq,e] at run
    have first := ((Tile.scan_iff (S := S) (a := a) (p := x.2) (by omega)).mp run).2
    exact ⟨by omega,first.join rest⟩

/-- If all the literal pieces scan successfully and meet from rank 0 to rank 520198, the key check passes. -/
theorem chain_check {S : Store} {ps : List (Nat × List Tile.Run)}
    (h : chained 0 ps 520198 = true)
    (ok : ∀ x, x ∈ ps → gridScan S x.1 x.2 = true) : check (tables S) = true :=
  span_check.mpr (chain_span h (Nat.le_refl _) ok).2

end Graph.Binding.KeyPack

namespace GlobalCheck
open Graph.Binding Graph.Binding.KeyPack Folded.Order

/-- The unchanged global stages on packed tables. The contour and key checks use their compressed
scans. The payment and graph row checks, the seeds and the assembly are the original Booleans. -/
def slim (s : Packet) (S : Store) (f : Skel) (cs : List ℕ) : Bool :=
  (PayCheck.check s.e s.q (packed S) (payBook s) &&
      ContourBinding.slimAccept (raw s) (prices s) f) &&
    (((gridKeys S cs && Mask.seeds (packed S) s.p) &&
        Mask.blocksOK (packed S) s.p s.strict) && localOK (swap s (packed S)))

/-- Exact replacement. The premises compare data: the store agrees with the packet on
the read ranges, and the literal tree is the filled tree of its states. -/
theorem accept_slim (s : Packet) (S : Store) (f : Skel) (cs : List ℕ)
    (hd : Agree s.d (tables S)) (ht : s.tree = fillTree (book s) f) :
    slim s S f cs = accept s := by
  have tree : ContourBinding.accept (book s) s.tree =
      ContourBinding.slimAccept (raw s) (prices s) f := by
    rw [ht]
    exact ContourBinding.slim_accept (raw s) (prices s) f
  have whole : accept (swap s (tables S)) =
      ((PayCheck.check s.e s.q (tables S) (payBook s) &&
          ContourBinding.accept (book s) s.tree) &&
        (((Graph.Binding.check (tables S) && Mask.seeds (tables S) s.p) &&
          Mask.blocksOK (tables S) s.p s.strict) && localOK (swap s (tables S)))) := rfl
  rw [slim,packed_eq,gridKeys_eq,← tree,← whole]
  exact accept_swap s hd

theorem slim_sound {s : Packet} {S : Store} {f : Skel} {cs : List ℕ}
    (hd : Agree s.d (tables S)) (ht : s.tree = fillTree (book s) f)
    (ok : slim s S f cs = true) : accept s = true :=
  (accept_slim s S f cs hd ht).symm.trans ok

/-- Both premises hold for the packed form of any accepted packet. No accepted packet is
lost, and neither premise is an extra restriction on production data. -/
theorem slim_complete (s : Packet) (cs : List ℕ) (ok : accept s = true) :
    slim s (encode s.d) (Folded.Order.strip s.tree.forest) cs = true := by
  have valid : Folded.Order.check (book s) s.tree = true :=
    (ContourBinding.accepted (contour s ok)).1
  exact (accept_slim s _ _ cs (encode_agree s ok) (tree_filled valid)).trans ok

/-- The conjuncts of `slim`, for separate receipts. Literal pieces supply the key check. -/
theorem slim_parts {s : Packet} {S : Store} {f : Skel} {cs : List ℕ}
    {ps : List (ℕ × List Tile.Run)}
    (pay : PayCheck.check s.e s.q (packed S) (payBook s) = true)
    (tree : ContourBinding.slimAccept (raw s) (prices s) f = true)
    (meets : chained 0 ps 520198 = true)
    (keys : ∀ x, x ∈ ps → gridScan S x.1 x.2 = true)
    (seeds : Mask.seeds (packed S) s.p = true)
    (blocks : Mask.blocksOK (packed S) s.p s.strict = true)
    (rest : localOK (swap s (packed S)) = true) : slim s S f cs = true := by
  have all : gridKeys S cs = true := (gridKeys_iff S cs).mpr (chain_check meets keys)
  simp only [slim,pay,tree,all,seeds,blocks,rest,Bool.and_self]

/-- Every accepted packet has packed tables that agree with its own at each checked
block address and row, and that pass the original key check. -/
theorem accept_packs (s : Packet) (ok : accept s = true) :
    Graph.Binding.check (tables (encode s.d)) = true ∧
      (∀ i, i < 520198 → Bv (tables (encode s.d)) i = Bv s.d i) ∧
      ∀ c, c < 392348 → (tables (encode s.d)).rows c = s.d.rows c := by
  have h := encode_agree s ok
  refine ⟨encode_accepts (Mask.split_checks (graph s ok)).1,fun i hi => ?_,
    fun c hc => (h.rows c hc).symm⟩
  rw [Bv,Bv,h.blocks i hi]

end GlobalCheck

namespace Sharded
open Graph.Binding Graph.Binding.KeyPack

/-- The 128 existing key receipts from literal packed pieces. The packet keeps its own
tables. Only agreement on the read ranges is needed. -/
theorem grid_receipts (x : Input) (S : Store) (h : Agree x.data.d (tables S))
    {ps : List (ℕ × List Tile.Run)} (meets : chained 0 ps 520198 = true)
    (ok : ∀ y, y ∈ ps → gridScan S y.1 y.2 = true) : Complete x key 128 := by
  intro j hj
  have all : allShards (keyOK (tables S)) = true := chain_check meets ok
  constructor
  change shardOK (keyOK x.data.d) j = true
  rw [h.keyOK_eq]
  exact List.all_eq_true.mp all j (List.mem_range.mpr hj)

/-- The 96 existing receipts of the graph row check, from the packed rows. -/
theorem packed_masks (x : Input) (S : Store) (h : Agree x.data.d (tables S))
    (ok : ∀ j, j < 96 → Mask.part (packed S) x.data.p x.data.strict j = true) :
    Complete x mask 96 := by
  intro j hj
  constructor
  change Mask.part x.data.d x.data.p x.data.strict j = true
  rw [h.part_eq,← packed_eq]
  exact ok j hj

end Sharded
