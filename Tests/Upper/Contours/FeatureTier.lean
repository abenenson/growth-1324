import Growth1324.Upper.Check.Contours.Tiers.SharedFeatures
import Tests.Support.Shared.Refuses

/-! Typed clients and symbolic mutations. A content change is required when
the same values could occur in two differently labelled cells. -/
namespace HoistTests
open Hoist Sharded GlobalCheck Assembly Folded.Order Folded.Order.Arithmetic

variable (x y : Input) (c c' : Cache x) (b : Cache y) (t : Bool)

theorem table_binding (j : ℕ) (ok : Ticket x c (some t) j)
    (_other : Ticket x c' (some t) j) (_foreign : Ticket y b (some t) j)
    (_site : Ticket x c none j) (_next : Ticket x c (some t) (j+1))
    (_tier : Ticket x c (some (!t)) j) : Ticket x c (some t) j := by
  refuses exact _other
  refuses exact _foreign
  refuses exact _site
  refuses exact _next
  refuses exact _tier
  exact ok

theorem one_owner (h : Receipts x c) (tag : Option Bool) (p : Fin (size x tag)) :
    ∃! j, Ticket x c tag j ∧ Graph.Binding.Mask.start j ≤ p.val ∧
      p.val < Graph.Binding.Mask.start j + Sharded.width (size x tag) j := by
  have b := (ownership (j := p.val / 4096)).mpr ⟨p.isLt,rfl⟩
  exact ⟨_,⟨h tag _ (lt_of_le_of_lt b.1 p.isLt),b⟩,fun _ a => (ownership.mp a.2).2.symm⟩

theorem no_padding (tag : Option Bool) (j : ℕ)
    (bad : size x tag ≤ Graph.Binding.Mask.start j) : ¬ Ticket x c tag j := by
  exact fun h => (not_lt.mpr bad) ((window_iff _).mp h.success).1

theorem bad_cell (tag : Option Bool) (p : Fin (size x tag)) (bad : test x c tag p ≠ true) :
    ¬ Ticket x c tag (p.val / 4096) := by
  exact fun h => bad (((window_iff _).mp h.success).2 p rfl)

theorem wrong_site (i : Fin x.data.n) (j : Fin 26)
    (bad : feature c.values i j ≠ Hoist.source x i j) : ¬ Receipts x c := by
  exact fun h => bad (congrFun (congrFun ((receipts_iff x c).mp h).1 i) j)

theorem wrong_pick (i : Fin x.data.n) (j : Fin (x.data.tiers t).k) (other : Fin 26)
    (swap : feature c.values i ((x.data.tiers t).pick j) = Hoist.source x i other)
    (diff : Hoist.source x i other ≠ Hoist.source x i ((x.data.tiers t).pick j)) : ¬ Receipts x c := by
  exact wrong_site x c _ _ (fun he => diff (swap.symm.trans he))

theorem negative (h : Receipts x c) (i : Fin x.data.n) (j : Fin 26)
    (small : Hoist.source x i j < 2^42) : (cachedBook x c).φ i j < 0 := by
  change signed c.values i j < 0
  rw [signed,((receipts_iff x c).mp h).1,sub_neg]
  exact_mod_cast small

theorem typed_client {d : ContourParts.Directory} {cap : ℕ} {ns : List ℕ}
    (r : ContourParts.PacketReceipts x d cap ns) (h : Receipts x c)
    (_wrong : Receipts x c') (_other : ContourParts.PacketReceipts y d cap ns)
    (ok : tiers x c = true) : ContourParts.tiersLeft x = true := by
  refuses exact (tiersLeft_iff x c r _wrong).mp ok
  refuses exact (tiersLeft_iff x c _other h).mp ok
  exact (tiersLeft_iff x c r h).mp ok

theorem original_client {d : ContourParts.Directory} {cap : ℕ} {ns : List ℕ}
    (r : ContourParts.PacketReceipts x d cap ns) (h : Receipts x c)
    (ok : tiers x c = true) :
    Assembly.packedOK x.data.e (book x.data) x.data.tree (x.data.tiers t) = true := by
  exact (Fused.packed_iff _ _ (Fused.validated x r)).mp (tier_at x c h ok t)

variable {n : ℕ} (D : Tier n) (M : Hoist.Matrix D) (k l : Lane D.r D.k) (q u : Col D.k)

theorem exact_width (_long : Vector (ℤ × ℤ) (Hoist.count D + 1)) :
    ∃ a : Vector (ℤ × ℤ) (Hoist.count D), a = M.rounded := by
  refuses have _ : Vector (ℤ × ℤ) (Hoist.count D) := _long
  have _ : Vector (ℤ × ℤ) (Hoist.count D) := M.rounded
  exact ⟨M.rounded,rfl⟩

theorem no_alias (eq : slots D (k,q) = slots D (l,u)) : k = l ∧ q = u := by
  exact Prod.mk.inj ((slots D).injective eq)

theorem physical_order :
    (slots D (k,q)).val = q.2.val + D.k*q.1.val + 8*D.k*(D.idx.symm k).val := by
  rfl

theorem wrong_weight (bad : weights D M k q ≠ original D k q) : ¬ Exact D M := by
  exact fun h => bad (congrFun (congrFun h.1 k) q)

theorem transposed (swap : (entry D M k q).1 =
    closeCoeff (fun i j => D.A j i) (original D) (30+D.z) q k)
    (diff : closeCoeff (fun i j => D.A j i) (original D) (30+D.z) q k ≠
      closeCoeff D.A (original D) (30+D.z) q k) : ¬ Exact D M := by
  exact fun h => diff (swap.symm.trans (congrArg Prod.fst (h.2 k q)))

theorem lane_reordered (wrong : entry D M k q = pair D (original D) l q)
    (diff : pair D (original D) l q ≠ pair D (original D) k q) : ¬ Exact D M := by
  exact fun h => diff (wrong.symm.trans (h.2 k q))

theorem row_reordered (wrong : entry D M k q = pair D (original D) k u)
    (diff : pair D (original D) k u ≠ pair D (original D) k q) : ¬ Exact D M := by
  exact fun h => diff (wrong.symm.trans (h.2 k q))

theorem alias_values (same : entry D M k q = entry D M l u)
    (diff : pair D (original D) k q ≠ pair D (original D) l u) : ¬ Exact D M := by
  exact fun h => diff ((h.2 k q).symm.trans (same.trans (h.2 l u)))

theorem swapped_parts (wrong : (entry D M k q).2 = closeCoeff D.A (original D) (30+D.z) q k)
    (diff : closeCoeff D.A (original D) (30+D.z) q k ≠
      directCoeff D.A (original D) (30+D.z) q k) : ¬ Exact D M := by
  exact fun h => diff (wrong.symm.trans (congrArg Prod.snd (h.2 k q)))

theorem minus_sign (wrong : (entry D M k q).2 = -directCoeff D.A (original D) (30+D.z) q k)
    (nz : directCoeff D.A (original D) (30+D.z) q k ≠ 0) : ¬ Exact D M := by
  intro h
  have eq := wrong.symm.trans (congrArg Prod.snd (h.2 k q))
  change -directCoeff D.A (original D) (30+D.z) q k = directCoeff D.A (original D) (30+D.z) q k at eq
  omega

variable (e : Contour.Site ≃ Fin n) (B : Book) (T : Tree) (v : Features n)
  (i : Fin n) (r : Fin 8)

theorem wrong_placement (a b : Fin D.m) (ne : a ≠ b)
    (bad : (D.S (D.idx a) (r,i)).sumWord.lane = b.val) :
    packed e B T D v M ≠ true := by
  intro h
  rw [packed,decide_eq_true_eq] at h
  have p := h.2.2.2.2.1 (r,i)
  rw [placement,decide_eq_true_eq] at p
  exact ne (Fin.ext (((p.2 a).1).symm.trans bad))

theorem stale_root_offset (bad : (D.pack.offsets : ℤ) ≠
    Packed.pack (30+D.pack.a) (Folded.Order.width D.pack) (fun j => Packed.delta 30 (D.pack.modes j))) :
    packed e B T D v M ≠ true := by
  intro h
  rw [packed,decide_eq_true_eq] at h
  have root := h.1
  rw [Fused.rootOK,decide_eq_true_eq] at root
  have off := root.1
  rw [offsetsOK,decide_eq_true_eq] at off
  exact bad off.2.1

theorem stale_nearest_offset (bad : let s := D.R k (r,i);
    (s.offsets : ℤ) ≠ Packed.pack s.stride s.count (fun j => Packed.delta 60 (s.modes j))) :
    nearest e B D v M k ≠ true := by
  intro h
  simp only [nearest,Bool.and_eq_true,decide_eq_true_eq] at h
  have a := h.2 i r
  rw [nearRow,Bool.and_eq_true,Folded.Order.Arithmetic.readOK,decide_eq_true_eq] at a
  exact bad a.1.2.2.2.2.2.2.1

theorem stale_up_offset (bad : let s := (D.rows (r,i)).value;
    (s.offsets : ℤ) ≠ Packed.pack s.stride s.count (fun j => Packed.delta D.t (s.modes j))) :
    upwardCore e B D v ≠ true := by
  intro h
  simp only [upwardCore,Bool.and_eq_true,decide_eq_true_eq] at h
  have a := h.2 i r
  rw [rowOK,Bool.and_eq_true,Bool.and_eq_true,upOK,decide_eq_true_eq] at a
  exact bad a.1.1.2.2.2.2.2.2.1

theorem high_padding (bad : Fused.limit D.pack.a (Folded.Order.width D.pack) ≤ D.pack.root) :
    packed e B T D v M ≠ true := by
  intro h
  rw [packed,decide_eq_true_eq] at h
  have root := h.1
  rw [Fused.rootOK,decide_eq_true_eq] at root
  have mask := root.2.2.2
  rw [Fused.maskedWord,decide_eq_true_eq] at mask
  exact (not_lt.mpr bad) mask.1

theorem wrong_up_result (bad : amount D.t (D.rows (r,i)) ≠ Packed.rd D.t .up (upper D v i r)) :
    upwardCore e B D v ≠ true := by
  exact fun h => bad (Hoist.ceiling e B D v i r h).1

theorem wrong_nearest_result (bad : result (D.R k (r,i)) 60 ≠
    Packed.rd 60 .nearest (dots D v M (D.idx.symm k) i r).1) :
    nearest e B D v M k ≠ true := by
  exact fun h => bad (rounded e B D v M k i r h).1

end HoistTests
