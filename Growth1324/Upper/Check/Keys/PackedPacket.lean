import Growth1324.Upper.Check.Packet.WindowBound
import Growth1324.Upper.Check.Keys.RoutedRows
import Growth1324.Upper.Keys.Scan.ScanPlan

/-! Transport of a whole packet to the packed tables.

`Agree d e` says that two tables coincide at the 520198 rank addresses and the 392348 row addresses.
Every graph reader in the acceptance Boolean stays inside these ranges, so each stage is equal on
`d` and `e`: the payment check (`PayCheck.check`), the key check (`Graph.Binding.check`), the seeds,
the graph row check (`Mask.blocksOK`) and the assembly. This holds for rejected packets too. -/
namespace Graph.Binding

structure Agree (d e : Tables) : Prop where
  blocks : ∀ i, i < 520198 → d.blocks i = e.blocks i
  rows : ∀ c, c < 392348 → d.rows c = e.rows c

namespace Agree

variable {d e : Tables} {p : Mask.Plan} {strict : Bool} {n c : ℕ}

theorem symm (h : Agree d e) : Agree e d :=
  ⟨fun i hi => (h.blocks i hi).symm,fun c hc => (h.rows c hc).symm⟩

/-! ### Guarded reads -/

theorem fetchBlock_eq (h : Agree d e) : fetchBlock d = fetchBlock e := by
  funext i
  unfold fetchBlock
  by_cases hi : i < 520198
  · rw [ite_eq_left hi,ite_eq_left hi,h.blocks i hi]
  · rw [ite_eq_right hi,ite_eq_right hi]

theorem fetchRow_eq (h : Agree d e) : fetchRow d = fetchRow e := by
  funext c
  unfold fetchRow
  by_cases hc : c < 392348
  · rw [ite_eq_left hc,ite_eq_left hc,h.rows c hc]
  · rw [ite_eq_right hc,ite_eq_right hc]

theorem readSpan_eq (h : Agree d e) : readSpan d = readSpan e := by
  funext a n
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [readSpan,readSpan,h.fetchBlock_eq,ih]

theorem fetchWindow_eq (h : Agree d e) : fetchWindow d = fetchWindow e := by
  funext w
  unfold fetchWindow
  rw [h.readSpan_eq]

theorem tv_eq (h : Agree d e) (hc : c < 392348) (r : Fin 8) : Tv d c r = Tv e c r := by
  unfold Tv
  rw [h.rows c hc]

/-! ### Graph stages -/

theorem keyOK_eq (h : Agree d e) : keyOK d = keyOK e := by
  funext i
  unfold keyOK
  rw [h.fetchBlock_eq,h.fetchRow_eq,h.fetchWindow_eq]

theorem check_eq (h : Agree d e) : check d = check e := by
  unfold check
  rw [h.keyOK_eq]

theorem readRoot_eq (h : Agree d e) : Mask.readRoot d = Mask.readRoot e := by
  funext w
  unfold Mask.readRoot
  rw [h.fetchBlock_eq]

theorem rootOK_eq (h : Agree d e) : Mask.rootOK d p = Mask.rootOK e p := by
  funext w
  unfold Mask.rootOK
  rw [h.readRoot_eq]

theorem seeds_eq (h : Agree d e) : Mask.seeds d p = Mask.seeds e p := by
  unfold Mask.seeds
  rw [h.rootOK_eq]

theorem blockOK_eq (h : Agree d e) : Mask.blockOK d p strict = Mask.blockOK e p strict := by
  funext c
  unfold Mask.blockOK
  rw [h.fetchRow_eq]

theorem part_eq (h : Agree d e) : Mask.part d p strict = Mask.part e p strict := by
  funext j
  unfold Mask.part
  rw [h.blockOK_eq]

theorem blocksOK_eq (h : Agree d e) :
    Mask.blocksOK d p strict = Mask.blocksOK e p strict := by
  unfold Mask.blocksOK
  rw [h.part_eq]

theorem verify_eq (h : Agree d e) : Mask.verify d p strict = Mask.verify e p strict := by
  unfold Mask.verify
  rw [h.check_eq,h.seeds_eq,h.blocksOK_eq]

/-! ### Payments and assembly -/

theorem pay_eq (h : Agree d e) (E : Contour.Site ≃ Fin n) (q : ExactGap.Weights)
    (b : PayCheck.Book n) : PayCheck.check E q d b = PayCheck.check E q e b := by
  have g : PayCheck.codeOK E q d b = PayCheck.codeOK E q e b := by
    funext w
    unfold PayCheck.codeOK
    rw [h.readRoot_eq]
  unfold PayCheck.check
  rw [g]

theorem route_eq (h : Agree d e) (hc : c < 392348) (t : Bool) (z : Fin 8 → ℤ) :
    Assembly.routeOK d p c t z = Assembly.routeOK e p c t z := by
  rw [Bool.eq_iff_iff,Assembly.routeOK,Assembly.routeOK,decide_eq_true_eq,decide_eq_true_eq]
  simp only [h.tv_eq hc]

theorem guard_eq (h : Agree d e) (hc : c < 392348) (b : PayCheck.Book n)
    (D : Assembly.Tier n) (v : Assembly.Block D) (u : Assembly.CopiesInt) :
    Assembly.blockGuard b D v d p u c = Assembly.blockGuard b D v e p u c := by
  unfold Assembly.blockGuard
  rw [h.route_eq hc]

theorem allBlocks_eq (h : Agree d e) (b : PayCheck.Book n) (u : Assembly.CopiesInt)
    (tiers : Bool → Assembly.Tier n)
    (rows : (c : Fin 392348) → Assembly.Block (tiers (p.coarse c.val))) :
    Assembly.allBlocks b d p u tiers rows = Assembly.allBlocks b e p u tiers rows := by
  unfold Assembly.allBlocks
  refine congrArg PayCheck.every (funext fun c => ?_)
  rw [h.guard_eq c.isLt]

theorem assembly_eq (h : Agree d e) (E : Contour.Site ≃ Fin n) (q : ExactGap.Weights)
    (b : PayCheck.Book n) (u : Assembly.CopiesInt) (B : Folded.Order.Book)
    (tree : Folded.Order.Tree) (tiers : Bool → Assembly.Tier n)
    (rows : (c : Fin 392348) → Assembly.Block (tiers (p.coarse c.val))) :
    Assembly.assemblyOK E q b d p u B tree tiers rows =
      Assembly.assemblyOK E q b e p u B tree tiers rows := by
  unfold Assembly.assemblyOK
  rw [h.allBlocks_eq]

theorem small_eq (h : Agree d e) (hc : c < 392348) (b : PayCheck.Book n)
    (u : Assembly.CopiesInt) (P : Bool → Coefficient.Policy) (D : Assembly.Tier n)
    (v : Assembly.Block D) (E : Coefficient.Expansion D) :
    Coefficient.smallBlock b p u c P D v E d = Coefficient.smallBlock b p u c P D v E e := by
  unfold Coefficient.smallBlock
  rw [h.route_eq hc]

end Agree
end Graph.Binding

namespace GlobalCheck
open Graph.Binding Graph.Binding.KeyPack

/-- The same packet with another table. No other field depends on the table. -/
def swap (s : Packet) (d : Tables) : Packet := { s with d := d }

/-- The whole acceptance Boolean is unchanged. This covers the payment check, the contour check, the
key check, the seeds, the graph row check and the assembly in one statement. -/
theorem accept_swap (s : Packet) {d : Tables} (h : Agree s.d d) :
    accept (swap s d) = accept s := by
  have pay : PayCheck.check (swap s d).e (swap s d).q (swap s d).d (payBook (swap s d)) =
      PayCheck.check s.e s.q s.d (payBook s) := (h.pay_eq s.e s.q (payBook s)).symm
  have tree : ContourBinding.accept (book (swap s d)) (swap s d).tree =
      ContourBinding.accept (book s) s.tree := rfl
  have graph : Mask.verify (swap s d).d (swap s d).p (swap s d).strict =
      Mask.verify s.d s.p s.strict := h.verify_eq.symm
  have rest : localOK (swap s d) = localOK s :=
    (h.assembly_eq s.e s.q (payBook s) s.u (book s) s.tree s.tiers s.rows).symm
  unfold accept
  rw [pay,tree,graph,rest]

/-- The packed form of an accepted packet agrees with its own tables. The keys give
the block addresses and the graph row check gives the rows. -/
theorem encode_agree (s : Packet) (ok : accept s = true) :
    Agree s.d (tables (encode s.d)) := by
  obtain ⟨c,_,b⟩ := Mask.split_checks (graph s ok)
  have good := global_sound c
  exact ⟨fun i hi => (all_blocks good hi).2.1.trans (congrArg some (encode_blk good hi).symm),
    fun j hj => (Assembly.encode_checked (Mask.blocks_iff.mp b j hj)).symm⟩

/-- An accepted packet is also accepted in its packed form. -/
theorem pack_accept (s : Packet) (ok : accept s = true) :
    accept (swap s (tables (encode s.d))) = true :=
  (accept_swap s (encode_agree s ok)).trans ok

/-- A store that agrees with the packet can replace its tables in both directions. -/
theorem store_accept (s : Packet) (S : Store) (h : Agree s.d (tables S)) :
    accept (swap s (tables S)) = true ↔ accept s = true := by
  rw [accept_swap s h]

/-- For packed tables, the conjunct of the key check is any complete set of canonical pieces. The
other conjuncts are the original Booleans. -/
theorem accept_shards (s : Packet) (S : Store) (hd : s.d = tables S) (cs : List ℕ) :
    accept s = true ↔
      (PayCheck.check s.e s.q s.d (payBook s) = true ∧
        ContourBinding.accept (book s) s.tree = true) ∧
      (((∀ x, x ∈ Tile.pieces cs 0 Tile.canon →
          Tile.scan Graph.operands Graph.within S x.1 x.2 = true) ∧
        Mask.seeds s.d s.p = true) ∧ Mask.blocksOK s.d s.p s.strict = true) ∧
      localOK s = true := by
  have keys : Graph.Binding.check s.d = true ↔ ∀ x, x ∈ Tile.pieces cs 0 Tile.canon →
      Tile.scan Graph.operands Graph.within S x.1 x.2 = true := by
    rw [hd]
    exact (Tile.shard_scan cs).symm
  rw [accept,Mask.verify,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    Bool.and_eq_true,Bool.and_eq_true,keys]

/-- Every accepted packet passes the complete canonical scan in packed form. -/
theorem pack_pieces (s : Packet) (ok : accept s = true) (cs : List ℕ) :
    ∀ x, x ∈ Tile.pieces cs 0 Tile.canon →
      Tile.scan Graph.operands Graph.within (encode s.d) x.1 x.2 = true :=
  (Tile.shard_scan cs).mpr (encode_accepts (Mask.split_checks (graph s ok)).1)

end GlobalCheck

namespace Sharded
open Graph.Binding Graph.Binding.KeyPack

/-- The shard input over the swapped packet. The coefficient data keep their types. -/
def swap (x : Input) (d : Tables) : Input :=
  ⟨GlobalCheck.swap x.data d,x.policy,x.expansion,x.transfer⟩

/-- The sharded acceptance Boolean is unchanged as well. -/
theorem accept_swap (x : Input) {d : Tables} (h : Agree x.data.d d) :
    Sharded.accept (swap x d) = Sharded.accept x := by
  have pay : PayCheck.check x.data.e x.data.q d (GlobalCheck.payBook x.data) =
      PayCheck.check x.data.e x.data.q x.data.d (GlobalCheck.payBook x.data) :=
    (h.pay_eq _ _ _).symm
  have seed : Mask.seeds d x.data.p = Mask.seeds x.data.d x.data.p := h.seeds_eq.symm
  have g : guards (swap x d) = guards x := by
    change ((PayCheck.check x.data.e x.data.q d (GlobalCheck.payBook x.data) &&
        ContourBinding.accept (GlobalCheck.book x.data) x.data.tree) &&
      Mask.seeds d x.data.p && tierGuards x) = guards x
    rw [pay,seed]
    rfl
  have k : key (swap x d) = key x := congrArg shardOK h.keyOK_eq.symm
  have m : mask (swap x d) = mask x := h.part_eq.symm
  have b : block (swap x d) = block x := by
    refine congrArg Sharded.window (funext fun c => ?_)
    change decide (x.data.p.use c.val ≠ 0 →
        Coefficient.smallBlock (GlobalCheck.payBook x.data) x.data.p x.data.u c.val x.policy
          (x.data.tiers (x.data.p.coarse c.val)) (x.data.rows c)
          (x.expansion (x.data.p.coarse c.val)) d = true) = row x c
    rw [← h.small_eq c.isLt]
    rfl
  have t : dest (swap x d) = dest x := rfl
  have l : label (swap x d) = label x := rfl
  unfold Sharded.accept
  rw [g,k,m,b,t,l]

/-- Whole-packet transport at the sharded endpoint. -/
theorem pack_accept (x : Input) (ok : Sharded.accept x = true) :
    Sharded.accept (swap x (tables (encode x.data.d))) = true :=
  (accept_swap x (GlobalCheck.encode_agree x.data (Sharded.implies x ok))).trans ok

/-- Every receipt family of an accepted input has a counterpart on the packed tables. -/
theorem pack_receipts (x : Input) (ok : Sharded.accept x = true) :
    let y := swap x (tables (encode x.data.d))
    ((guards y = true ∧ (Complete y key 128 ∧ Complete y mask 96)) ∧
      (Complete y block 96 ∧ (Complete y dest 96 ∧ Complete y label 2))) :=
  (Sharded.accept_iff _).mp (pack_accept x ok)

/-- The existing 128 key receipts, from any complete set of canonical pieces. -/
theorem key_receipts (x : Input) (S : Store) (hd : x.data.d = tables S) {cs : List ℕ}
    (h : ∀ y, y ∈ Tile.pieces cs 0 Tile.canon →
      Tile.scan Graph.operands Graph.within S y.1 y.2 = true) : Complete x key 128 := by
  intro j hj
  constructor
  change shardOK (keyOK x.data.d) j = true
  rw [hd]
  exact Tile.old_shards h j hj

end Sharded
